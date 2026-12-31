/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First012/Proofs/ColumnBatches/Batch020
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First012/Proofs/ColumnBatches/Batch020.coefficient_0764_0924
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Entries013Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Ordered013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Ordered014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Entries022Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Entries027Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Entries034Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.MapsAndSupport053
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Pairs053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Pairs053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Pairs053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0764_0924 :
    rowColumnCheck integerGrams directData pair0764 924 = true := by
  apply row_decoded_column integerGrams directData pair0764 pair0924
    924 pair_query0924.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0764 pair0924
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0764 pair0924
      12 38 15 39 0
      0 0 0 0
      pair_query0764.permutations pair_query0924.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0764 pair0924
        764 924 73 3 1 4 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0764 pair_query0924
        holo_map073 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 15 39 38
        128 1 3 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0819 ordered_query2651
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 39 15 38
        201 3 1 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0843 ordered_query1043
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 15 39 12
        201 3 9 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2561 ordered_query2625
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 39 15 12
        128 1 37 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2585 ordered_query1017
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1493 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0764_2103 :
    rowColumnCheck integerGrams directData pair0764 2103 = true := by
  apply row_decoded_column integerGrams directData pair0764 pair2103
    2103 pair_query2103.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0764 pair2103
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0764 pair2103
      12 38 48 63 0
      0 0 0 0
      pair_query0764.permutations pair_query2103.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0764 pair2103
        764 2103 73 3 1 7 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0764 pair_query2103
        holo_map073 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 48 63 38
        89 3 1 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0852 ordered_query4259
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 63 48 38
        16 1 6 21 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0867 ordered_query3254
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0261 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 48 63 12
        16 1 31 16 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2594 ordered_query4233
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1256 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 63 48 12
        89 3 14 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2609 ordered_query3228
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0764_2178 :
    rowColumnCheck integerGrams directData pair0764 2178 = true := by
  apply row_decoded_column integerGrams directData pair0764 pair2178
    2178 pair_query2178.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0764 pair2178
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0764 pair2178
      12 38 53 58 0
      0 0 0 0
      pair_query0764.permutations pair_query2178.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0764 pair2178
        764 2178 73 3 1 8 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0764 pair_query2178
        holo_map073 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 53 58 38
        17 1 6 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0857 ordered_query3924
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 58 53 38
        88 3 1 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0862 ordered_query3589
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 53 58 12
        88 3 16 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2599 ordered_query3898
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 58 53 12
        17 1 21 16 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2604 ordered_query3563
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0856 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0765_0174 :
    rowColumnCheck integerGrams directData pair0765 174 = true := by
  apply row_decoded_column integerGrams directData pair0765 pair0174
    174 pair_query0174.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0765 pair0174
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0765 pair0174
      12 39 2 43 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0765.permutations pair_query0174.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0765 pair0174
        765 174 201 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0765 pair_query0174
        holo_map201 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 2 43 39
        200 2 10 14 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0806 ordered_query2920
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0294 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 43 2 39
        1 1 6 2 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0847 ordered_query0173
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 2 43 12
        1 1 12 16 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query2615 ordered_query2893
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0496 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 43 2 12
        200 2 5 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2656 ordered_query0146
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0141 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0765_0423 :
    rowColumnCheck integerGrams directData pair0765 423 = true := by
  apply row_decoded_column integerGrams directData pair0765 pair0423
    423 pair_query0423.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0765 pair0423
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0765 pair0423
      12 39 6 42 0
      0 0 0 0
      pair_query0765.permutations pair_query0423.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0765 pair0423
        765 423 201 3 1 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0765 pair_query0423
        holo_map201 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 6 42 39
        204 2 24 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0810 ordered_query2853
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0686 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 42 6 39
        5 2 9 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0846 ordered_query0441
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0255 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 6 42 12
        5 2 12 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2619 ordered_query2826
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0354 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 42 6 12
        204 2 5 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2655 ordered_query0414
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0161 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0765_0656 :
    rowColumnCheck integerGrams directData pair0765 656 = true := by
  apply row_decoded_column integerGrams directData pair0765 pair0656
    656 pair_query0656.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0765 pair0656
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0765 pair0656
      12 39 10 41 0
      0 0 0 0
      pair_query0765.permutations pair_query0656.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0765 pair0656
        765 656 201 3 1 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0765 pair_query0656
        holo_map201 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 10 41 39
        140 2 24 14 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0814 ordered_query2786
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0686 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 41 10 39
        69 2 9 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0845 ordered_query0709
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0255 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 10 41 12
        69 2 12 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2623 ordered_query2759
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0354 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 41 10 12
        140 2 5 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2654 ordered_query0682
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0161 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0765_0765 :
    rowColumnCheck integerGrams directData pair0765 765 = true := by
  apply row_decoded_column integerGrams directData pair0765 pair0765
    765 pair_query0765.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0765 pair0765
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0765 pair0765
      12 39 12 39 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0765.permutations pair_query0765.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0765 pair0765
        765 765 201 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0765 pair_query0765
        holo_map201 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 12 39 39
        0 0 12 39 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0816 ordered_query2652
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0843 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 39 12 39
        201 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0843 ordered_query0843
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 12 39 12
        201 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query2625 ordered_query2625
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 39 12 12
        0 0 39 12 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query2652 ordered_query0816
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2625 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0765_0820 :
    rowColumnCheck integerGrams directData pair0765 820 = true := by
  apply row_decoded_column integerGrams directData pair0765 pair0820
    820 pair_query0820.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0765 pair0820
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0765 pair0820
      12 39 13 40 0
      0 0 0 0
      pair_query0765.permutations pair_query0820.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0765 pair0820
        765 820 201 3 1 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0765 pair_query0820
        holo_map201 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 13 40 39
        8 1 3 37 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0817 ordered_query2719
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 40 13 39
        193 3 1 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0844 ordered_query0910
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 13 40 12
        193 3 9 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2626 ordered_query2692
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 40 13 12
        8 1 27 13 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2653 ordered_query0883
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1093 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0765_0870 :
    rowColumnCheck integerGrams directData pair0765 870 = true := by
  apply row_decoded_column integerGrams directData pair0765 pair0870
    870 pair_query0870.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0765 pair0870
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0765 pair0870
      12 39 14 37 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0765.permutations pair_query0870.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0765 pair0870
        765 870 201 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0765 pair_query0870
        holo_map201 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 14 37 39
        136 1 3 7 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0818 ordered_query2518
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 37 14 39
        65 2 1 3 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0841 ordered_query0977
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 14 37 12
        65 2 12 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2627 ordered_query2491
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0346 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 37 14 12
        136 1 17 13 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query2650 ordered_query0950
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0693 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0765_0923 :
    rowColumnCheck integerGrams directData pair0765 923 = true := by
  apply row_decoded_column integerGrams directData pair0765 pair0923
    923 pair_query0923.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0765 pair0923
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0765 pair0923
      12 39 15 38 0
      0 0 0 0
      pair_query0765.permutations pair_query0923.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0765 pair0923
        765 923 201 3 1 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0765 pair_query0923
        holo_map201 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 15 38 39
        128 1 3 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0819 ordered_query2585
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 38 15 39
        73 3 1 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0842 ordered_query1044
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 15 38 12
        73 3 9 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2628 ordered_query2558
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 38 15 12
        128 1 27 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2651 ordered_query1017
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1093 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0765_2121 :
    rowColumnCheck integerGrams directData pair0765 2121 = true := by
  apply row_decoded_column integerGrams directData pair0765 pair2121
    2121 pair_query2121.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0765 pair2121
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0765 pair2121
      12 39 49 63 0
      0 0 0 0
      pair_query0765.permutations pair_query2121.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0765 pair2121
        765 2121 201 3 1 7 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0765 pair_query2121
        holo_map201 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 49 63 39
        217 3 1 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0853 ordered_query4260
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 63 49 39
        16 1 6 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0867 ordered_query3322
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0262 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 49 63 12
        16 1 32 16 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2662 ordered_query4233
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 63 49 12
        217 3 14 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2676 ordered_query3295
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0765_2179 :
    rowColumnCheck integerGrams directData pair0765 2179 = true := by
  apply row_decoded_column integerGrams directData pair0765 pair2179
    2179 pair_query2179.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0765 pair2179
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0765 pair2179
      12 39 53 59 0
      0 0 0 0
      pair_query0765.permutations pair_query2179.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0765 pair2179
        765 2179 201 3 1 8 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0765 pair_query2179
        holo_map201 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 53 59 39
        17 1 6 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0857 ordered_query3992
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 59 53 39
        216 3 1 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0863 ordered_query3590
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 53 59 12
        216 3 16 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2666 ordered_query3965
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 59 53 12
        17 1 22 16 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2672 ordered_query3563
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0896 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0766_0238 :
    rowColumnCheck integerGrams directData pair0766 238 = true := by
  apply row_decoded_column integerGrams directData pair0766 pair0238
    238 pair_query0238.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0766 pair0238
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0766 pair0238
      12 40 3 43 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0766.permutations pair_query0238.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0766 pair0238
        766 238 193 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0766 pair_query0238
        holo_map193 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 3 43 40
        192 2 10 14 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0807 ordered_query2921
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0294 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 43 3 40
        1 1 6 3 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0847 ordered_query0241
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0243 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 3 43 12
        1 1 13 16 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query2683 ordered_query2893
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0536 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 43 3 12
        192 2 5 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2723 ordered_query0213
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0141 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0766_0483 :
    rowColumnCheck integerGrams directData pair0766 483 = true := by
  apply row_decoded_column integerGrams directData pair0766 pair0483
    483 pair_query0483.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0766 pair0483
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0766 pair0483
      12 40 7 42 0
      0 0 0 0
      pair_query0766.permutations pair_query0483.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0766 pair0483
        766 483 193 3 1 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0766 pair_query0483
        holo_map193 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 7 42 40
        196 2 24 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0811 ordered_query2854
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0686 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 42 7 40
        5 2 9 4 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0846 ordered_query0509
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0256 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 7 42 12
        5 2 13 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2687 ordered_query2826
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0382 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 42 7 12
        196 2 5 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2722 ordered_query0481
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0161 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0766_0712 :
    rowColumnCheck integerGrams directData pair0766 712 = true := by
  apply row_decoded_column integerGrams directData pair0766 pair0712
    712 pair_query0712.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0766 pair0712
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0766 pair0712
      12 40 11 41 0
      0 0 0 0
      pair_query0766.permutations pair_query0712.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0766 pair0712
        766 712 193 3 1 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0766 pair_query0712
        holo_map193 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 11 41 40
        132 2 24 14 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0815 ordered_query2787
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0686 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 41 11 40
        69 2 9 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0845 ordered_query0777
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0256 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 11 41 12
        69 2 13 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2691 ordered_query2759
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0382 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 41 11 12
        132 2 5 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2721 ordered_query0749
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0161 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0766_0766 :
    rowColumnCheck integerGrams directData pair0766 766 = true := by
  apply row_decoded_column integerGrams directData pair0766 pair0766
    766 pair_query0766.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0766 pair0766
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0766 pair0766
      12 40 12 40 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0766.permutations pair_query0766.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0766 pair0766
        766 766 193 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0766 pair_query0766
        holo_map193 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 12 40 40
        0 0 12 40 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0816 ordered_query2720
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0844 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 40 12 40
        193 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0844 ordered_query0844
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 12 40 12
        193 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query2692 ordered_query2692
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 40 12 12
        0 0 40 12 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query2720 ordered_query0816
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2692 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0766_0819 :
    rowColumnCheck integerGrams directData pair0766 819 = true := by
  apply row_decoded_column integerGrams directData pair0766 pair0819
    819 pair_query0819.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0766 pair0819
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0766 pair0819
      12 40 13 39 0
      0 0 0 0
      pair_query0766.permutations pair_query0819.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0766 pair0819
        766 819 193 3 1 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0766 pair_query0819
        holo_map193 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 13 39 40
        8 1 3 27 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0817 ordered_query2653
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 39 13 40
        201 3 1 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0843 ordered_query0911
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 13 39 12
        201 3 10 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2693 ordered_query2625
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 39 13 12
        8 1 37 13 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2719 ordered_query0883
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1493 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0766_0871 :
    rowColumnCheck integerGrams directData pair0766 871 = true := by
  apply row_decoded_column integerGrams directData pair0766 pair0871
    871 pair_query0871.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0766 pair0871
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0766 pair0871
      12 40 14 38 0
      0 0 0 0
      pair_query0766.permutations pair_query0871.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0766 pair0871
        766 871 193 3 1 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0766 pair_query0871
        holo_map193 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 14 38 40
        136 1 3 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0818 ordered_query2586
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 38 14 40
        73 3 1 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0842 ordered_query0978
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 14 38 12
        73 3 10 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2694 ordered_query2558
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 38 14 12
        136 1 37 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2718 ordered_query0950
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1493 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0766_0922 :
    rowColumnCheck integerGrams directData pair0766 922 = true := by
  apply row_decoded_column integerGrams directData pair0766 pair0922
    922 pair_query0922.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0766 pair0922
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0766 pair0922
      12 40 15 37 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0766.permutations pair_query0922.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0766 pair0922
        766 922 193 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0766 pair_query0922
        holo_map193 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 15 37 40
        128 1 3 7 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0819 ordered_query2519
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 37 15 40
        65 2 1 4 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0841 ordered_query1045
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 15 37 12
        65 2 13 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2695 ordered_query2491
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0374 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 37 15 12
        128 1 17 13 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query2717 ordered_query1017
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0693 (by decide +kernel))
  · exact scalar030_03

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
