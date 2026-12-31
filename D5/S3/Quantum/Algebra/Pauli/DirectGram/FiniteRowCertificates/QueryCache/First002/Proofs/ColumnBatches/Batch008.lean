/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First002/Proofs/ColumnBatches/Batch008
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First002/Proofs/ColumnBatches/Batch008.coefficient_0141_0206
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Entries002Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Entries002Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Ordered002Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Ordered003Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Ordered004Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Ordered005Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Ordered006Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Ordered007Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Scalars057
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.MapsAndSupport058
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0141_0206 :
    rowColumnCheck integerGrams directData pair0141 206 = true := by
  apply row_decoded_column integerGrams directData pair0141 pair0206
    206 pair_query0206.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0141 pair0206
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0141 pair0206
      2 10 3 11 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0141.permutations pair_query0206.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0141 pair0206
        141 206 68 1 2 3 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0141 pair_query0206
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 3 11 10
        8 1 20 32 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0137 ordered_query0747
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0832 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 11 3 10
        76 2 8 9 28
        1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query0145 ordered_query0211
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 3 11 2
        76 2 18 19 28
        1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query0673 ordered_query0739
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0523 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 11 3 2
        8 1 22 30 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0681 ordered_query0203
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0910 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0141_0270 :
    rowColumnCheck integerGrams directData pair0141 270 = true := by
  apply row_decoded_column integerGrams directData pair0141 pair0270
    270 pair_query0270.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0141 pair0270
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0141 pair0270
      2 10 4 12 0
      0 0 0 0
      pair_query0141.permutations pair_query0270.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0141 pair0270
        141 270 68 1 2 10 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0141 pair_query0270
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 4 12 10
        140 2 1 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0138 ordered_query0814
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 12 4 10
        200 2 1 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0146 ordered_query0278
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 4 12 2
        200 2 21 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0674 ordered_query0806
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0598 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 12 4 2
        140 2 21 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0682 ordered_query0270
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0598 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0141_0333 :
    rowColumnCheck integerGrams directData pair0141 333 = true := by
  apply row_decoded_column integerGrams directData pair0141 pair0333
    333 pair_query0333.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0141 pair0333
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0141 pair0333
      2 10 5 13 0
      0 0 0 0
      pair_query0141.permutations pair_query0333.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0141 pair0333
        141 333 68 1 2 11 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0141 pair_query0333
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 5 13 10
        132 2 8 27 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0139 ordered_query0881
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 13 5 10
        192 2 8 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0147 ordered_query0345
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 5 13 2
        192 2 22 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0675 ordered_query0873
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0635 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 13 5 2
        132 2 22 19 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0683 ordered_query0337
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0635 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0141_0395 :
    rowColumnCheck integerGrams directData pair0141 395 = true := by
  apply row_decoded_column integerGrams directData pair0141 pair0395
    395 pair_query0395.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0141 pair0395
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0141 pair0395
      2 10 6 14 0
      0 0 0 0
      pair_query0141.permutations pair_query0395.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0141 pair0395
        141 395 68 1 2 12 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0141 pair_query0395
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 6 14 10
        4 1 2 32 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0140 ordered_query0948
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 14 6 10
        64 1 2 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0148 ordered_query0412
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 6 14 2
        64 1 22 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0676 ordered_query0940
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0892 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 14 6 2
        4 1 22 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0684 ordered_query0404
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0892 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0141_0456 :
    rowColumnCheck integerGrams directData pair0141 456 = true := by
  apply row_decoded_column integerGrams directData pair0141 pair0456
    456 pair_query0456.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0141 pair0456
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0141 pair0456
      2 10 7 15 0
      0 0 0 0
      pair_query0141.permutations pair_query0456.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0141 pair0456
        141 456 68 1 2 13 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0141 pair_query0456
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 7 15 10
        12 2 8 27 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0141 ordered_query1015
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 15 7 10
        72 2 8 27 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0149 ordered_query0479
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 7 15 2
        72 2 22 19 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0677 ordered_query1007
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0635 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 15 7 2
        12 2 22 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0685 ordered_query0471
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0635 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0141_0957 :
    rowColumnCheck integerGrams directData pair0141 957 = true := by
  apply row_decoded_column integerGrams directData pair0141 pair0957
    957 pair_query0957.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0141 pair0957
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0141 pair0957
      2 10 16 21 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0141.permutations pair_query0957.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0141 pair0957
        141 957 68 1 2 4 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0141 pair_query0957
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 16 21 10
        138 2 1 12 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0150 ordered_query1417
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 21 16 10
        206 3 0 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0155 ordered_query1082
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 16 21 2
        206 3 2 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query0686 ordered_query1409
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 21 16 2
        138 2 3 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0691 ordered_query1074
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0094 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0141_1152 :
    rowColumnCheck integerGrams directData pair0141 1152 = true := by
  apply row_decoded_column integerGrams directData pair0141 pair1152
    1152 pair_query1152.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0141 pair1152
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0141 pair1152
      2 10 20 22 0
      0 0 0 0
      pair_query0141.permutations pair_query1152.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0141 pair1152
        141 1152 68 1 2 14 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0141 pair_query1152
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 20 22 10
        142 3 0 13 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0154 ordered_query1484
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 22 20 10
        202 3 0 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0156 ordered_query1350
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 20 22 2
        202 3 5 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0690 ordered_query1476
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0101 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 22 20 2
        142 3 5 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0692 ordered_query1342
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0101 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0141_1293 :
    rowColumnCheck integerGrams directData pair0141 1293 = true := by
  apply row_decoded_column integerGrams directData pair0141 pair1293
    1293 pair_query1293.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0141 pair1293
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0141 pair1293
      2 10 23 28 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0141.permutations pair_query1293.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0141 pair1293
        141 1293 68 1 2 5 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0141 pair_query1293
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 23 28 10
        170 2 1 12 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0157 ordered_query1886
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 28 23 10
        238 3 0 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0162 ordered_query1551
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 23 28 2
        238 3 2 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query0693 ordered_query1878
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 28 23 2
        170 2 3 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0698 ordered_query1543
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0094 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0141_1460 :
    rowColumnCheck integerGrams directData pair0141 1460 = true := by
  apply row_decoded_column integerGrams directData pair0141 pair1460
    1460 pair_query1460.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0141 pair1460
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0141 pair1460
      2 10 27 29 0
      0 0 0 0
      pair_query0141.permutations pair_query1460.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0141 pair1460
        141 1460 68 1 2 15 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0141 pair_query1460
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 27 29 10
        174 3 0 13 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0161 ordered_query1953
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 29 27 10
        234 3 0 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0163 ordered_query1819
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 27 29 2
        234 3 5 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0697 ordered_query1945
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0101 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 29 27 2
        174 3 5 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0699 ordered_query1811
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0101 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0141_1580 :
    rowColumnCheck integerGrams directData pair0141 1580 = true := by
  apply row_decoded_column integerGrams directData pair0141 pair1580
    1580 pair_query1580.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0141 pair1580
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0141 pair1580
      2 10 30 35 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0141.permutations pair_query1580.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0141 pair1580
        141 1580 68 1 2 6 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0141 pair_query1580
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 30 35 10
        168 2 1 12 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0164 ordered_query2355
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 35 30 10
        236 3 0 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0169 ordered_query2020
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 30 35 2
        236 3 2 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query0700 ordered_query2347
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 35 30 2
        168 2 3 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0705 ordered_query2012
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0094 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0141_1719 :
    rowColumnCheck integerGrams directData pair0141 1719 = true := by
  apply row_decoded_column integerGrams directData pair0141 pair1719
    1719 pair_query1719.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0141 pair1719
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0141 pair1719
      2 10 34 36 0
      0 0 0 0
      pair_query0141.permutations pair_query1719.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0141 pair1719
        141 1719 68 1 2 16 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0141 pair_query1719
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 34 36 10
        172 3 0 13 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0168 ordered_query2422
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 36 34 10
        232 3 0 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0170 ordered_query2288
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 34 36 2
        232 3 5 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0704 ordered_query2414
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0101 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 36 34 2
        172 3 5 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0706 ordered_query2280
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0101 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0141_1818 :
    rowColumnCheck integerGrams directData pair0141 1818 = true := by
  apply row_decoded_column integerGrams directData pair0141 pair1818
    1818 pair_query1818.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0141 pair1818
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0141 pair1818
      2 10 37 42 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0141.permutations pair_query1818.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0141 pair1818
        141 1818 68 1 2 7 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0141 pair_query1818
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 37 42 10
        137 2 1 12 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0171 ordered_query2824
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 42 37 10
        205 3 0 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0176 ordered_query2489
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 37 42 2
        205 3 2 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query0707 ordered_query2816
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 42 37 2
        137 2 3 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0712 ordered_query2481
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0094 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0141_1929 :
    rowColumnCheck integerGrams directData pair0141 1929 = true := by
  apply row_decoded_column integerGrams directData pair0141 pair1929
    1929 pair_query1929.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0141 pair1929
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0141 pair1929
      2 10 41 43 0
      0 0 0 0
      pair_query0141.permutations pair_query1929.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0141 pair1929
        141 1929 68 1 2 17 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0141 pair_query1929
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 41 43 10
        141 3 0 13 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0175 ordered_query2891
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 43 41 10
        201 3 0 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0177 ordered_query2757
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 41 43 2
        201 3 5 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0711 ordered_query2883
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0101 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 43 41 2
        141 3 5 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0713 ordered_query2749
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0101 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0141_2073 :
    rowColumnCheck integerGrams directData pair0141 2073 = true := by
  apply row_decoded_column integerGrams directData pair0141 pair2073
    2073 pair_query2073.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0141 pair2073
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0141 pair2073
      2 10 47 52 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0141.permutations pair_query2073.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0141 pair2073
        141 2073 68 1 2 8 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0141 pair_query2073
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 47 52 10
        153 2 1 12 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0181 ordered_query3494
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 52 47 10
        221 3 0 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0186 ordered_query3159
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 47 52 2
        221 3 2 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query0717 ordered_query3486
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 52 47 2
        153 2 3 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0722 ordered_query3151
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0094 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0141_2144 :
    rowColumnCheck integerGrams directData pair0141 2144 = true := by
  apply row_decoded_column integerGrams directData pair0141 pair2144
    2144 pair_query2144.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0141 pair2144
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0141 pair2144
      2 10 51 53 0
      0 0 0 0
      pair_query0141.permutations pair_query2144.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0141 pair2144
        141 2144 68 1 2 18 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0141 pair_query2144
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 51 53 10
        157 3 0 13 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0185 ordered_query3561
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 53 51 10
        217 3 0 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0187 ordered_query3427
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 51 53 2
        217 3 5 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0721 ordered_query3553
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0101 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 53 51 2
        157 3 5 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0723 ordered_query3419
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0101 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0141_2228 :
    rowColumnCheck integerGrams directData pair0141 2228 = true := by
  apply row_decoded_column integerGrams directData pair0141 pair2228
    2228 pair_query2228.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0141 pair2228
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0141 pair2228
      2 10 57 62 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0141.permutations pair_query2228.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0141 pair2228
        141 2228 68 1 2 9 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0141 pair_query2228
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 57 62 10
        152 2 1 12 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0191 ordered_query4164
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 62 57 10
        220 3 0 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0196 ordered_query3829
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 57 62 2
        220 3 2 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query0727 ordered_query4156
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 62 57 2
        152 2 3 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0732 ordered_query3821
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0094 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0141_2259 :
    rowColumnCheck integerGrams directData pair0141 2259 = true := by
  apply row_decoded_column integerGrams directData pair0141 pair2259
    2259 pair_query2259.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0141 pair2259
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0141 pair2259
      2 10 61 63 0
      0 0 0 0
      pair_query0141.permutations pair_query2259.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0141 pair2259
        141 2259 68 1 2 19 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0141 pair_query2259
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 61 63 10
        156 3 0 13 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0195 ordered_query4231
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 63 61 10
        216 3 0 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0197 ordered_query4097
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 61 63 2
        216 3 5 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0731 ordered_query4223
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0101 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 63 61 2
        156 3 5 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0733 ordered_query4089
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0101 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0142_0009 :
    rowColumnCheck integerGrams directData pair0142 9 = true := by
  apply row_decoded_column integerGrams directData pair0142 pair0009
    9 pair_query0009.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0142 pair0009
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0142 pair0009
      2 11 0 9 0
      0 0 0 0
      pair_query0142.permutations pair_query0009.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0142 pair0009
        142 9 76 2 8 0 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0142 pair_query0009
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 0 9 11
        136 1 10 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0134 ordered_query0614
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0422 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 9 0 11
        196 2 8 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0143 ordered_query0011
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 0 9 2
        196 2 17 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0737 ordered_query0605
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0495 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 9 0 2
        136 1 32 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0746 ordered_query0002
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1280 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0142_0074 :
    rowColumnCheck integerGrams directData pair0142 74 = true := by
  apply row_decoded_column integerGrams directData pair0142 pair0074
    74 pair_query0074.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0142 pair0074
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0142 pair0074
      2 11 1 8 0
      0 0 0 0
      pair_query0142.permutations pair_query0074.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0142 pair0074
        142 74 76 2 8 1 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0142 pair_query0074
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 1 8 11
        128 1 20 2 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0135 ordered_query0547
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0802 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 8 1 11
        204 2 1 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0142 ordered_query0078
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 1 8 2
        204 2 19 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0738 ordered_query0538
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0542 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 8 1 2
        128 1 12 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0745 ordered_query0069
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0510 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
