/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First011/Proofs/Columns05
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite coefficient_0682_2250 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First011/Proofs/Columns05.coefficient_0682_2250
   digest: Exact coefficient_0682_2250 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Entries011Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Entries011Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Entries011Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Ordered011Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0682_2250 :
    rowColumnCheck integerGrams directData pair0682 2250 = true := by
  apply row_decoded_column integerGrams directData pair0682 pair2250
    2250 pair_query2250.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0682 pair2250
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0682 pair2250
      11 11 60 60 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query0682.permutations pair_query2250.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0682 pair2250
        682 2250 0 0 11 60 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query0682 pair_query2250
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0797 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 60 60 11
        84 2 4 13 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query0797 ordered_query4031
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0125 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_0682_2257 :
    rowColumnCheck integerGrams directData pair0682 2257 = true := by
  apply row_decoded_column integerGrams directData pair0682 pair2257
    2257 pair_query2257.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0682 pair2257
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0682 pair2257
      11 11 61 61 234991000459037721666828060
      23630461384664711678333171940
      pair_query0682.permutations pair_query2257.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0682 pair2257
        682 2257 0 0 11 61 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0682 pair_query2257
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0798 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 61 61 11
        208 3 5 13 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0798 ordered_query4098
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0103 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0682_2263 :
    rowColumnCheck integerGrams directData pair0682 2263 = true := by
  apply row_decoded_column integerGrams directData pair0682 pair2263
    2263 pair_query2263.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0682 pair2263
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0682 pair2263
      11 11 62 62 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query0682.permutations pair_query2263.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0682 pair2263
        682 2263 0 0 11 62 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query0682 pair_query2263
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0799 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 62 62 11
        144 2 3 12 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query0799 ordered_query4165
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0096 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_0682_2268 :
    rowColumnCheck integerGrams directData pair0682 2268 = true := by
  apply row_decoded_column integerGrams directData pair0682 pair2268
    2268 pair_query2268.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0682 pair2268
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0682 pair2268
      11 11 63 63 234991000459037721666828060
      23630461384664711678333171940
      pair_query0682.permutations pair_query2268.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0682 pair2268
        682 2268 0 0 11 63 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0682 pair_query2268
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0800 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 63 63 11
        148 3 5 13 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0800 ordered_query4232
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0103 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0682_2272 :
    rowColumnCheck integerGrams directData pair0682 2272 = true := by
  apply row_decoded_column integerGrams directData pair0682 pair2272
    2272 pair_query2272.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0682 pair2272
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0682 pair2272
      11 11 64 64 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query0682.permutations pair_query2272.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0682 pair2272
        682 2272 0 0 11 64 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query0682 pair_query2272
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0801 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 64 64 11
        214 4 0 5 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query0801 ordered_query4299
        mixed_map214 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0005 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_0682_2275 :
    rowColumnCheck integerGrams directData pair0682 2275 = true := by
  apply row_decoded_column integerGrams directData pair0682 pair2275
    2275 pair_query2275.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0682 pair2275
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0682 pair2275
      11 11 65 65 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query0682.permutations pair_query2275.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0682 pair2275
        682 2275 0 0 11 65 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query0682 pair_query2275
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0802 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 65 65 11
        246 4 0 5 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query0802 ordered_query4366
        mixed_map246 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0005 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_0682_2277 :
    rowColumnCheck integerGrams directData pair0682 2277 = true := by
  apply row_decoded_column integerGrams directData pair0682 pair2277
    2277 pair_query2277.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0682 pair2277
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0682 pair2277
      11 11 66 66 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query0682.permutations pair_query2277.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0682 pair2277
        682 2277 0 0 11 66 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query0682 pair_query2277
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0803 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 66 66 11
        244 4 0 5 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query0803 ordered_query4433
        First066Data.first066_mixed_map244 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0005 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_0683_0007 :
    rowColumnCheck integerGrams directData pair0683 7 = true := by
  apply row_decoded_column integerGrams directData pair0683 pair0007
    7 pair_query0007.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0683 pair0007
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0683 pair0007
      11 12 0 7 0
      0 0 0 0
      pair_query0683.permutations pair_query0007.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0683 pair0007
        683 7 132 2 11 0 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0683 pair_query0007
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 0 7 12
        196 2 17 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0737 ordered_query0481
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0497 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 7 0 12
        64 1 23 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0744 ordered_query0012
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0920 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 0 7 11
        64 1 10 33 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0804 ordered_query0480
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0433 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 7 0 11
        196 2 24 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0811 ordered_query0011
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0672 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0683_0072 :
    rowColumnCheck integerGrams directData pair0683 72 = true := by
  apply row_decoded_column integerGrams directData pair0683 pair0072
    72 pair_query0072.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0683 pair0072
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34242231940427512342629963675) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34243527198477718498674462165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0683 pair0072
      11 12 1 6 181455657647865285794310501300
      (-34242231940427512342629963675) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34243527198477718498674462165)
      pair_query0683.permutations pair_query0072.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0683 pair0072
        683 72 132 2 11 9 14
        1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0683 pair_query0072
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 1 6 12
        204 2 19 21 28
        (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query0738 ordered_query0414
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0553 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 6 1 12
        72 2 23 1 28
        (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0743 ordered_query0079
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0645 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 1 6 11
        72 2 10 26 28
        1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0805 ordered_query0413
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0306 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 6 1 11
        204 2 24 8 28
        (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query0810 ordered_query0078
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0680 (by decide +kernel))
  · exact scalar056_03

theorem coefficient_0683_0136 :
    rowColumnCheck integerGrams directData pair0683 136 = true := by
  apply row_decoded_column integerGrams directData pair0683 pair0136
    136 pair_query0136.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0683 pair0136
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (34242231940427512342629963675 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34243527198477718498674462165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0683 pair0136
      11 12 2 5 (-181455657647865285794310501300)
      34242231940427512342629963675 8754044484232528676503037730 8754044484232528676503037730 34243527198477718498674462165
      pair_query0683.permutations pair_query0136.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0683 pair0136
        683 136 132 2 11 8 14
        1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0683 pair_query0136
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 2 5 12
        76 2 19 21 28
        1 (-1) (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query0739 ordered_query0347
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0553 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 5 2 12
        200 2 23 1 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0742 ordered_query0146
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0645 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 2 5 11
        200 2 10 26 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0806 ordered_query0346
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0306 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 5 2 11
        76 2 24 8 28
        (-1) 1 (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query0809 ordered_query0145
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0680 (by decide +kernel))
  · exact scalar056_08

theorem coefficient_0683_0199 :
    rowColumnCheck integerGrams directData pair0683 199 = true := by
  apply row_decoded_column integerGrams directData pair0683 pair0199
    199 pair_query0199.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0683 pair0199
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0683 pair0199
      11 12 3 4 0
      0 0 0 0
      pair_query0683.permutations pair_query0199.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0683 pair0199
        683 199 132 2 11 1 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0683 pair_query0199
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 3 4 12
        68 1 13 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0740 ordered_query0280
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0540 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 4 3 12
        192 2 21 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0741 ordered_query0213
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0589 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 3 4 11
        192 2 10 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0807 ordered_query0279
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 4 3 11
        68 1 30 3 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0808 ordered_query0212
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1203 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0683_0515 :
    rowColumnCheck integerGrams directData pair0683 515 = true := by
  apply row_decoded_column integerGrams directData pair0683 pair0515
    515 pair_query0515.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0683 pair0515
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (56544334180757666293273558335 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 57733260208285083762609634365))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0683 pair0515
      11 12 8 15 (-184442809528552495319483134050)
      56544334180757666293273558335 (-12648297200492626168200029325) (-12648297200492626168200029325) 57733260208285083762609634365
      pair_query0683.permutations pair_query0515.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0683 pair0515
        683 515 132 2 11 10 14
        1 1 (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0683 pair_query0515
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 8 15 12
        128 1 12 13 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query0745 ordered_query1017
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0493 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 15 8 12
        4 1 23 20 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0752 ordered_query0548
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0940 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 8 15 11
        4 1 30 33 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0812 ordered_query1016
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 15 8 11
        128 1 3 2 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0819 ordered_query0547
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0122 (by decide +kernel))
  · exact scalar056_09

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
