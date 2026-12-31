/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First005/Proofs/ColumnBatches/Batch027
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First005/Proofs/ColumnBatches/Batch027.coefficient_0367_1866
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Entries005Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Entries005Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Ordered005Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Ordered006Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Ordered007Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Ordered008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Ordered009Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Ordered011Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Ordered013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Entries024Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.MapsAndSupport027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Pairs027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Pairs027Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Pairs034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Scalars036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.MapsAndSupport041
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Pairs041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Pairs041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Pairs041Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.MapsAndSupport043
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.MapsAndSupport054
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Entries058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0367_1866 :
    rowColumnCheck integerGrams directData pair0367 1866 = true := by
  apply row_decoded_column integerGrams directData pair0367 pair1866
    1866 pair_query1866.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0367 pair1866
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0367 pair1866
      5 47 38 61 0
      0 0 0 0
      pair_query0367.permutations pair_query1866.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0367 pair1866
        367 1866 29 3 2 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0367 pair_query1866
        holo_map029 holo_dim3 holo_nums3
        entry_holo3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 38 61 47
        5 2 2 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0373 ordered_query4134
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 61 38 47
        24 2 2 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0396 ordered_query2593
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 38 61 5
        24 2 20 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3187 ordered_query4092
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0571 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 61 38 5
        5 2 20 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3210 ordered_query2551
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0571 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0367_1944 :
    rowColumnCheck integerGrams directData pair0367 1944 = true := by
  apply row_decoded_column integerGrams directData pair0367 pair1944
    1944 pair_query1944.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0367 pair1944
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0367 pair1944
      5 47 41 58 0
      0 0 0 0
      pair_query0367.permutations pair_query1944.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0367 pair1944
        367 1944 29 3 2 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0367 pair_query1944
        holo_map029 holo_dim3 holo_nums3
        entry_holo3_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 41 58 47
        9 2 2 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0376 ordered_query3933
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 58 41 47
        20 2 2 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0393 ordered_query2794
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 41 58 5
        20 2 20 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3190 ordered_query3891
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0571 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 58 41 5
        9 2 20 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3207 ordered_query2752
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0571 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0368_0051 :
    rowColumnCheck integerGrams directData pair0368 51 = true := by
  apply row_decoded_column integerGrams directData pair0368 pair0051
    51 pair_query0051.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0368 pair0051
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0368 pair0051
      5 48 0 51 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query0368.permutations pair_query0051.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0368 pair0051
        368 51 21 2 2 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query0368 pair_query0051
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 0 51 48
        12 2 17 15 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query0335 ordered_query3465
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0491 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 51 0 48
        25 2 2 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query0386 ordered_query0048
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 0 51 5
        25 2 17 11 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query3216 ordered_query3422
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0487 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 51 0 5
        12 2 6 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query3267 ordered_query0005
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0168 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_0368_0305 :
    rowColumnCheck integerGrams directData pair0368 305 = true := by
  apply row_decoded_column integerGrams directData pair0368 pair0305
    305 pair_query0305.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0368 pair0305
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0368 pair0305
      5 48 4 47 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0368.permutations pair_query0305.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0368 pair0305
        368 305 21 2 2 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0368 pair_query0305
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 4 47 48
        8 1 11 8 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0339 ordered_query3197
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0448 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 47 4 48
        29 3 2 1 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0382 ordered_query0316
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 4 47 5
        29 3 8 7 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3220 ordered_query3154
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 47 4 5
        8 1 18 1 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3263 ordered_query0273
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0721 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0368_0368 :
    rowColumnCheck integerGrams directData pair0368 368 = true := by
  apply row_decoded_column integerGrams directData pair0368 pair0368
    368 pair_query0368.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0368 pair0368
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0368 pair0368
      5 48 5 48 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query0368.permutations pair_query0368.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0368 pair0368
        368 368 21 2 2 2 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query0368 pair_query0368
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 5 48 48
        0 0 5 48 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query0340 ordered_query3264
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0383 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 48 5 48
        21 2 2 2 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query0383 ordered_query0383
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 5 48 5
        21 2 11 11 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query3221 ordered_query3221
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0319 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 48 5 5
        0 0 48 5 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query3264 ordered_query0340
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3221 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_0368_0430 :
    rowColumnCheck integerGrams directData pair0368 430 = true := by
  apply row_decoded_column integerGrams directData pair0368 pair0430
    430 pair_query0430.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0368 pair0430
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0368 pair0430
      5 48 6 49 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query0368.permutations pair_query0430.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0368 pair0430
        368 430 21 2 2 3 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query0368 pair_query0430
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 6 49 48
        128 1 31 28 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query0341 ordered_query3331
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 49 6 48
        149 3 4 3 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query0384 ordered_query0450
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 6 49 5
        149 3 10 9 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3222 ordered_query3288
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 49 6 5
        128 1 38 21 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3265 ordered_query0407
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1541 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_0368_0491 :
    rowColumnCheck integerGrams directData pair0368 491 = true := by
  apply row_decoded_column integerGrams directData pair0368 pair0491
    491 pair_query0491.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0368 pair0491
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0368 pair0491
      5 48 7 50 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query0368.permutations pair_query0491.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0368 pair0491
        368 491 21 2 2 4 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query0368 pair_query0491
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 7 50 48
        136 1 21 38 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query0342 ordered_query3398
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0878 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 50 7 48
        157 3 3 4 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query0385 ordered_query0517
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 7 50 5
        157 3 9 10 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3223 ordered_query3355
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 50 7 5
        136 1 28 31 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3266 ordered_query0474
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1151 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_0368_0553 :
    rowColumnCheck integerGrams directData pair0368 553 = true := by
  apply row_decoded_column integerGrams directData pair0368 pair0553
    553 pair_query0553.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0368 pair0553
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0368 pair0553
      5 48 8 53 0
      0 0 0 0
      pair_query0368.permutations pair_query0553.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0368 pair0553
        368 553 21 2 2 8 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0368 pair_query0553
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 8 53 48
        72 2 25 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0343 ordered_query3599
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0715 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 53 8 48
        93 3 5 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0388 ordered_query0584
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 8 53 5
        93 3 8 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3224 ordered_query3556
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 53 8 5
        72 2 6 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3269 ordered_query0541
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0188 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0368_0778 :
    rowColumnCheck integerGrams directData pair0368 778 = true := by
  apply row_decoded_column integerGrams directData pair0368 pair0778
    778 pair_query0778.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0368 pair0778
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0368 pair0778
      5 48 12 52 0
      0 0 0 0
      pair_query0368.permutations pair_query0778.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0368 pair0778
        368 778 21 2 2 9 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0368 pair_query0778
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 12 52 48
        76 2 21 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0347 ordered_query3532
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0603 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 52 12 48
        89 3 6 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0387 ordered_query0852
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 12 52 5
        89 3 8 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3228 ordered_query3489
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 52 12 5
        76 2 6 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3268 ordered_query0809
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0192 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0368_1184 :
    rowColumnCheck integerGrams directData pair0368 1184 = true := by
  apply row_decoded_column integerGrams directData pair0368 pair1184
    1184 pair_query1184.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0368 pair1184
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0368 pair1184
      5 48 20 54 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0368.permutations pair_query1184.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0368 pair1184
        368 1184 21 2 2 5 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0368 pair_query1184
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 20 54 48
        10 2 2 15 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0355 ordered_query3666
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 54 20 48
        31 4 0 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0389 ordered_query1388
        mixed_map031 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 20 54 5
        31 4 3 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3236 ordered_query3623
        mixed_map031 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 54 20 5
        10 2 6 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3270 ordered_query1345
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0179 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0368_1486 :
    rowColumnCheck integerGrams directData pair0368 1486 = true := by
  apply row_decoded_column integerGrams directData pair0368 pair1486
    1486 pair_query1486.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0368 pair1486
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0368 pair1486
      5 48 27 55 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0368.permutations pair_query1486.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0368 pair1486
        368 1486 21 2 2 6 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0368 pair_query1486
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 27 55 48
        42 2 2 15 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0362 ordered_query3733
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 55 27 48
        63 4 0 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0390 ordered_query1857
        mixed_map063 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 27 55 5
        63 4 3 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3243 ordered_query3690
        mixed_map063 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 55 27 5
        42 2 6 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3271 ordered_query1814
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0179 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0368_1739 :
    rowColumnCheck integerGrams directData pair0368 1739 = true := by
  apply row_decoded_column integerGrams directData pair0368 pair1739
    1739 pair_query1739.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0368 pair1739
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0368 pair1739
      5 48 34 56 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0368.permutations pair_query1739.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0368 pair1739
        368 1739 21 2 2 7 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0368 pair_query1739
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 34 56 48
        40 2 2 15 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0369 ordered_query3800
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 56 34 48
        61 4 0 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0391 ordered_query2326
        mixed_map061 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 34 56 5
        61 4 3 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3250 ordered_query3757
        mixed_map061 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 56 34 5
        40 2 6 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3272 ordered_query2283
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0179 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0368_1837 :
    rowColumnCheck integerGrams directData pair0368 1837 = true := by
  apply row_decoded_column integerGrams directData pair0368 pair1837
    1837 pair_query1837.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0368 pair1837
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0368 pair1837
      5 48 37 61 0
      0 0 0 0
      pair_query0368.permutations pair_query1837.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0368 pair1837
        368 1837 21 2 2 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0368 pair_query1837
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 37 61 48
        13 3 2 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0372 ordered_query4135
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 61 37 48
        24 2 2 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0396 ordered_query2527
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 37 61 5
        24 2 21 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3253 ordered_query4092
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0599 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 61 37 5
        13 3 14 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3277 ordered_query2484
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0259 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0368_1943 :
    rowColumnCheck integerGrams directData pair0368 1943 = true := by
  apply row_decoded_column integerGrams directData pair0368 pair1943
    1943 pair_query1943.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0368 pair1943
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0368 pair1943
      5 48 41 57 0
      0 0 0 0
      pair_query0368.permutations pair_query1943.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0368 pair1943
        368 1943 21 2 2 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0368 pair_query1943
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 41 57 48
        9 2 2 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0376 ordered_query3867
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 57 41 48
        28 3 2 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0392 ordered_query2795
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 41 57 5
        28 3 14 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3257 ordered_query3824
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 57 41 5
        9 2 21 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3273 ordered_query2752
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0599 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0368_1974 :
    rowColumnCheck integerGrams directData pair0368 1974 = true := by
  apply row_decoded_column integerGrams directData pair0368 pair1974
    1974 pair_query1974.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0368 pair1974
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0368 pair1974
      5 48 42 63 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query0368.permutations pair_query1974.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0368 pair1974
        368 1974 21 2 2 12 14
        1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query0368 pair_query1974
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 42 63 48
        73 3 6 17 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0377 ordered_query4269
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 63 42 48
        92 3 5 17 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0398 ordered_query2862
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 42 63 5
        92 3 14 13 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3258 ordered_query4226
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0265 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 63 42 5
        73 3 14 12 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3279 ordered_query2819
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0264 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_0368_1997 :
    rowColumnCheck integerGrams directData pair0368 1997 = true := by
  apply row_decoded_column integerGrams directData pair0368 pair1997
    1997 pair_query1997.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0368 pair1997
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0368 pair1997
      5 48 43 62 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query0368.permutations pair_query1997.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0368 pair1997
        368 1997 21 2 2 13 14
        1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query0368 pair_query1997
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 43 62 48
        77 3 5 17 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0378 ordered_query4202
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 62 43 48
        88 3 6 17 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0397 ordered_query2929
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 43 62 5
        88 3 14 12 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3259 ordered_query4159
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0264 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 62 43 5
        77 3 14 13 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3278 ordered_query2886
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0265 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_0369_0246 :
    rowColumnCheck integerGrams directData pair0369 246 = true := by
  apply row_decoded_column integerGrams directData pair0369 pair0246
    246 pair_query0246.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0369 pair0246
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0369 pair0246
      5 49 3 51 0
      0 0 0 0
      pair_query0369.permutations pair_query0246.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0369 pair0246
        369 246 149 3 4 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0369 pair_query0246
        holo_map149 holo_dim3 holo_nums3
        entry_holo3_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 3 51 49
        140 2 18 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0338 ordered_query3466
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0519 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 51 3 49
        25 2 2 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0386 ordered_query0250
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 3 51 5
        25 2 18 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3286 ordered_query3422
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0515 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 51 3 5
        140 2 6 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3334 ordered_query0206
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0177 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0369_0308 :
    rowColumnCheck integerGrams directData pair0369 308 = true := by
  apply row_decoded_column integerGrams directData pair0369 pair0308
    308 pair_query0308.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0369 pair0308
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0369 pair0308
      5 49 4 50 0
      0 0 0 0
      pair_query0369.permutations pair_query0308.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0369 pair0308
        369 308 149 3 4 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0369 pair_query0308
        holo_map149 holo_dim3 holo_nums3
        entry_holo3_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 4 50 49
        8 1 11 38 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0339 ordered_query3399
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0478 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 50 4 49
        157 3 3 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0385 ordered_query0317
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 4 50 5
        157 3 8 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3287 ordered_query3355
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 50 4 5
        8 1 28 1 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3333 ordered_query0273
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1121 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0369_0369 :
    rowColumnCheck integerGrams directData pair0369 369 = true := by
  apply row_decoded_column integerGrams directData pair0369 pair0369
    369 pair_query0369.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0369 pair0369
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0369 pair0369
      5 49 5 49 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query0369.permutations pair_query0369.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0369 pair0369
        369 369 149 3 4 4 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query0369 pair_query0369
        holo_map149 holo_dim3 holo_nums3
        entry_holo3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 5 49 49
        0 0 5 49 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query0340 ordered_query3332
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0384 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 49 5 49
        149 3 4 4 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query0384 ordered_query0384
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 5 49 5
        149 3 9 9 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3288 ordered_query3288
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 49 5 5
        0 0 49 5 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3332 ordered_query0340
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3288 (by decide +kernel))
  · exact scalar056_13

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
