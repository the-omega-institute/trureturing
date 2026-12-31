/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First009/Proofs/ColumnBatches/Batch002
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First009/Proofs/ColumnBatches/Batch002.coefficient_0567_2272
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Entries009Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Entries009Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Entries009Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Ordered009Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Ordered010Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Ordered011Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Ordered013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Ordered014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Entries058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.MapsAndSupport058
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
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

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0567_2272 :
    rowColumnCheck integerGrams directData pair0567 2272 = true := by
  apply row_decoded_column integerGrams directData pair0567 pair2272
    2272 pair_query2272.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0567 pair2272
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0567 pair2272
      9 9 64 64 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query0567.permutations pair_query2272.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0567 pair2272
        567 2272 0 0 9 64 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query0567 pair_query2272
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0667 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 64 64 9
        94 4 0 5 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query0667 ordered_query4297
        mixed_map094 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0005 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_0567_2275 :
    rowColumnCheck integerGrams directData pair0567 2275 = true := by
  apply row_decoded_column integerGrams directData pair0567 pair2275
    2275 pair_query2275.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0567 pair2275
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0567 pair2275
      9 9 65 65 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query0567.permutations pair_query2275.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0567 pair2275
        567 2275 0 0 9 65 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query0567 pair_query2275
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0668 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 65 65 9
        126 4 0 5 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query0668 ordered_query4364
        mixed_map126 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0005 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_0567_2277 :
    rowColumnCheck integerGrams directData pair0567 2277 = true := by
  apply row_decoded_column integerGrams directData pair0567 pair2277
    2277 pair_query2277.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0567 pair2277
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0567 pair2277
      9 9 66 66 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query0567.permutations pair_query2277.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0567 pair2277
        567 2277 0 0 9 66 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query0567 pair_query2277
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0669 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 66 66 9
        124 4 0 5 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query0669 ordered_query4431
        First066Data.first066_mixed_map124 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0005 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_0568_0003 :
    rowColumnCheck integerGrams directData pair0568 3 = true := by
  apply row_decoded_column integerGrams directData pair0568 pair0003
    3 pair_query0003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0568 pair0003
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0568 pair0003
      9 10 0 3 0
      0 0 0 0
      pair_query0568.permutations pair_query0003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0568 pair0003
        568 3 128 1 12 0 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0568 pair_query0003
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 0 3 10
        76 2 17 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0603 ordered_query0211
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0485 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 3 0 10
        204 2 18 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0606 ordered_query0010
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0504 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 0 3 9
        204 2 17 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0670 ordered_query0210
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0485 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 3 0 9
        76 2 18 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0673 ordered_query0009
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0504 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0568_0068 :
    rowColumnCheck integerGrams directData pair0568 68 = true := by
  apply row_decoded_column integerGrams directData pair0568 pair0068
    68 pair_query0068.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0568 pair0068
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0568 pair0068
      9 10 1 2 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query0568.permutations pair_query0068.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0568 pair0068
        568 68 128 1 12 10 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query0568 pair_query0068
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 1 2 10
        68 1 11 2 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0604 ordered_query0144
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0442 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 2 1 10
        196 2 19 9 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0605 ordered_query0077
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0541 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 1 2 9
        196 2 18 8 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0671 ordered_query0143
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0512 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 2 1 9
        68 1 12 1 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0672 ordered_query0076
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0481 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_0568_0265 :
    rowColumnCheck integerGrams directData pair0568 265 = true := by
  apply row_decoded_column integerGrams directData pair0568 pair0265
    265 pair_query0265.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0568 pair0265
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0568 pair0265
      9 10 4 7 0
      0 0 0 0
      pair_query0568.permutations pair_query0265.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0568 pair0265
        568 265 128 1 12 1 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0568 pair_query0265
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0241 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 4 7 10
        72 2 21 27 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0607 ordered_query0479
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0615 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 7 4 10
        200 2 22 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0610 ordered_query0278
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0640 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 4 7 9
        200 2 21 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0674 ordered_query0478
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0615 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 7 4 9
        72 2 22 24 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0677 ordered_query0277
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0640 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0568_0326 :
    rowColumnCheck integerGrams directData pair0568 326 = true := by
  apply row_decoded_column integerGrams directData pair0568 pair0326
    326 pair_query0326.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0568 pair0326
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0568 pair0326
      9 10 5 6 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query0568.permutations pair_query0326.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0568 pair0326
        568 326 128 1 12 11 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query0568 pair_query0326
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 5 6 10
        64 1 21 32 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query0608 ordered_query0412
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0872 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 6 5 10
        192 2 23 27 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query0609 ordered_query0345
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0671 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 5 6 9
        192 2 22 26 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query0675 ordered_query0411
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0642 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 6 5 9
        64 1 22 31 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query0676 ordered_query0344
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0911 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_0568_0511 :
    rowColumnCheck integerGrams directData pair0568 511 = true := by
  apply row_decoded_column integerGrams directData pair0568 pair0511
    511 pair_query0511.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0568 pair0511
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0568 pair0511
      9 10 8 11 0
      0 0 0 0
      pair_query0568.permutations pair_query0511.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0568 pair0511
        568 511 128 1 12 2 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0568 pair_query0511
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 8 11 10
        8 1 12 32 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0611 ordered_query0747
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0512 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 11 8 10
        136 1 22 2 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0614 ordered_query0546
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0882 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 8 11 9
        136 1 12 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0678 ordered_query0746
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0512 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 11 8 9
        8 1 22 2 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0681 ordered_query0545
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0882 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0568_0568 :
    rowColumnCheck integerGrams directData pair0568 568 = true := by
  apply row_decoded_column integerGrams directData pair0568 pair0568
    568 pair_query0568.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0568 pair0568
    23865452385123749400000000000 16 4
    (81352034486840457608465657460 + (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0568 pair0568
      9 10 9 10 81352034486840457608465657460
      21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190
      pair_query0568.permutations pair_query0568.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0568 pair0568
        568 568 128 1 12 12 20
        (-1) (-1) 81352034486840457608465657460 81352034486840457608465657460
        _ _ IntegerQuarticData.holo1 pair_query0568 pair_query0568
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0252 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 9 10 10
        0 0 9 10 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query0612 ordered_query0680
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0613 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 10 9 10
        128 1 32 32 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query0613 ordered_query0613
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1312 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 9 10 9
        128 1 22 22 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query0679 ordered_query0679
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0902 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 10 9 9
        0 0 10 9 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query0680 ordered_query0612
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0679 (by decide +kernel))
  · exact scalar065_14

theorem coefficient_0568_0741 :
    rowColumnCheck integerGrams directData pair0568 741 = true := by
  apply row_decoded_column integerGrams directData pair0568 pair0741
    741 pair_query0741.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0568 pair0741
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0568 pair0741
      9 10 12 15 0
      0 0 0 0
      pair_query0568.permutations pair_query0741.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0568 pair0741
        568 741 128 1 12 3 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0568 pair_query0741
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0243 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 12 15 10
        12 2 21 27 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0615 ordered_query1015
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0615 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 15 12 10
        140 2 22 24 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0618 ordered_query0814
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0640 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 12 15 9
        140 2 21 27 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0682 ordered_query1014
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0615 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 15 12 9
        12 2 22 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0685 ordered_query0813
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0640 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0568_0794 :
    rowColumnCheck integerGrams directData pair0568 794 = true := by
  apply row_decoded_column integerGrams directData pair0568 pair0794
    794 pair_query0794.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0568 pair0794
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0568 pair0794
      9 10 13 14 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query0568.permutations pair_query0794.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0568 pair0794
        568 794 128 1 12 13 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query0568 pair_query0794
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 13 14 10
        4 1 21 32 40
        1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query0616 ordered_query0948
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0872 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 14 13 10
        132 2 23 27 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query0617 ordered_query0881
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0671 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 13 14 9
        132 2 22 26 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query0683 ordered_query0947
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0642 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 14 13 9
        4 1 22 31 40
        1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query0684 ordered_query0880
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0911 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_0568_0955 :
    rowColumnCheck integerGrams directData pair0568 955 = true := by
  apply row_decoded_column integerGrams directData pair0568 pair0955
    955 pair_query0955.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0568 pair0955
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0568 pair0955
      9 10 16 19 0
      0 0 0 0
      pair_query0568.permutations pair_query0955.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0568 pair0955
        568 955 128 1 12 4 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0568 pair_query0955
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 16 19 10
        78 3 2 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0619 ordered_query1283
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 19 16 10
        206 3 3 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0622 ordered_query1082
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 16 19 9
        206 3 2 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0686 ordered_query1282
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 19 16 9
        78 3 3 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0689 ordered_query1081
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0061 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0568_1004 :
    rowColumnCheck integerGrams directData pair0568 1004 = true := by
  apply row_decoded_column integerGrams directData pair0568 pair1004
    1004 pair_query1004.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0568 pair1004
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0568 pair1004
      9 10 17 18 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0568.permutations pair_query1004.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0568 pair1004
        568 1004 128 1 12 14 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0568 pair_query1004
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 17 18 10
        70 2 2 12 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0620 ordered_query1216
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 18 17 10
        198 3 4 10 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0621 ordered_query1149
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 17 18 9
        198 3 3 9 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0687 ordered_query1215
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 18 17 9
        70 2 3 11 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0688 ordered_query1148
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0095 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0568_1291 :
    rowColumnCheck integerGrams directData pair0568 1291 = true := by
  apply row_decoded_column integerGrams directData pair0568 pair1291
    1291 pair_query1291.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0568 pair1291
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0568 pair1291
      9 10 23 26 0
      0 0 0 0
      pair_query0568.permutations pair_query1291.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0568 pair1291
        568 1291 128 1 12 5 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0568 pair_query1291
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 23 26 10
        110 3 2 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0626 ordered_query1752
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 26 23 10
        238 3 3 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0629 ordered_query1551
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 23 26 9
        238 3 2 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0693 ordered_query1751
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 26 23 9
        110 3 3 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0696 ordered_query1550
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0061 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0568_1333 :
    rowColumnCheck integerGrams directData pair0568 1333 = true := by
  apply row_decoded_column integerGrams directData pair0568 pair1333
    1333 pair_query1333.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0568 pair1333
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0568 pair1333
      9 10 24 25 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0568.permutations pair_query1333.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0568 pair1333
        568 1333 128 1 12 15 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0568 pair_query1333
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0255 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 24 25 10
        102 2 2 12 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0627 ordered_query1685
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 25 24 10
        230 3 4 10 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0628 ordered_query1618
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 24 25 9
        230 3 3 9 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0694 ordered_query1684
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 25 24 9
        102 2 3 11 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0695 ordered_query1617
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0095 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0568_1578 :
    rowColumnCheck integerGrams directData pair0568 1578 = true := by
  apply row_decoded_column integerGrams directData pair0568 pair1578
    1578 pair_query1578.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0568 pair1578
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0568 pair1578
      9 10 30 33 0
      0 0 0 0
      pair_query0568.permutations pair_query1578.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0568 pair1578
        568 1578 128 1 12 6 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0568 pair_query1578
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 30 33 10
        108 3 2 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0633 ordered_query2221
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 33 30 10
        236 3 3 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0636 ordered_query2020
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 30 33 9
        236 3 2 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0700 ordered_query2220
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 33 30 9
        108 3 3 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0703 ordered_query2019
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0061 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0568_1613 :
    rowColumnCheck integerGrams directData pair0568 1613 = true := by
  apply row_decoded_column integerGrams directData pair0568 pair1613
    1613 pair_query1613.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0568 pair1613
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0568 pair1613
      9 10 31 32 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0568.permutations pair_query1613.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0568 pair1613
        568 1613 128 1 12 16 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0568 pair_query1613
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0256 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 31 32 10
        100 2 2 12 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0634 ordered_query2154
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 32 31 10
        228 3 4 10 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0635 ordered_query2087
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 31 32 9
        228 3 3 9 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0701 ordered_query2153
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 32 31 9
        100 2 3 11 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0702 ordered_query2086
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0095 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0568_1816 :
    rowColumnCheck integerGrams directData pair0568 1816 = true := by
  apply row_decoded_column integerGrams directData pair0568 pair1816
    1816 pair_query1816.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0568 pair1816
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0568 pair1816
      9 10 37 40 0
      0 0 0 0
      pair_query0568.permutations pair_query1816.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0568 pair1816
        568 1816 128 1 12 7 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0568 pair_query1816
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 37 40 10
        77 3 2 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0640 ordered_query2690
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 40 37 10
        205 3 3 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0643 ordered_query2489
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 37 40 9
        205 3 2 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0707 ordered_query2689
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 40 37 9
        77 3 3 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0710 ordered_query2488
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0061 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0568_1844 :
    rowColumnCheck integerGrams directData pair0568 1844 = true := by
  apply row_decoded_column integerGrams directData pair0568 pair1844
    1844 pair_query1844.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0568 pair1844
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0568 pair1844
      9 10 38 39 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0568.permutations pair_query1844.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0568 pair1844
        568 1844 128 1 12 17 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0568 pair_query1844
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0257 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 38 39 10
        69 2 2 12 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0641 ordered_query2623
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 39 38 10
        197 3 4 10 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0642 ordered_query2556
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 38 39 9
        197 3 3 9 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0708 ordered_query2622
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 39 38 9
        69 2 3 11 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0709 ordered_query2555
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0095 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0568_2071 :
    rowColumnCheck integerGrams directData pair0568 2071 = true := by
  apply row_decoded_column integerGrams directData pair0568 pair2071
    2071 pair_query2071.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0568 pair2071
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0568 pair2071
      9 10 47 50 0
      0 0 0 0
      pair_query0568.permutations pair_query2071.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0568 pair2071
        568 2071 128 1 12 8 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0568 pair_query2071
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 47 50 10
        93 3 2 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0650 ordered_query3360
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 50 47 10
        221 3 3 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0653 ordered_query3159
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 47 50 9
        221 3 2 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0717 ordered_query3359
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 50 47 9
        93 3 3 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0720 ordered_query3158
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0061 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
