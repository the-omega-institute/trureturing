/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First008/Proofs/ColumnBatches/Batch028
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First008/Proofs/ColumnBatches/Batch028.coefficient_0546_1221
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Ordered008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Ordered009Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Ordered010Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Ordered011Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Entries013Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.MapsAndSupport042
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Pairs042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.MapsAndSupport043
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0546_1221 :
    rowColumnCheck integerGrams directData pair0546 1221 = true := by
  apply row_decoded_column integerGrams directData pair0546 pair1221
    1221 pair_query1221.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0546 pair1221
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0546 pair1221
      8 46 21 45 0
      0 0 0 0
      pair_query0546.permutations pair_query1221.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0546 pair1221
        546 1221 101 3 0 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0546 pair_query1221
        holo_map101 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 21 45 46
        2 1 5 27 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0557 ordered_query3061
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 45 21 46
        103 3 0 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0581 ordered_query1453
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 21 45 8
        103 3 13 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3103 ordered_query3023
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 45 21 8
        2 1 37 15 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3127 ordered_query1415
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1495 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0546_1514 :
    rowColumnCheck integerGrams directData pair0546 1514 = true := by
  apply row_decoded_column integerGrams directData pair0546 pair1514
    1514 pair_query1514.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0546 pair1514
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0546 pair1514
      8 46 28 44 0
      0 0 0 0
      pair_query0546.permutations pair_query1514.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0546 pair1514
        546 1514 101 3 0 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0546 pair_query1514
        holo_map101 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 28 44 46
        34 1 5 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0564 ordered_query2994
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 44 28 46
        71 3 0 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0580 ordered_query1922
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 28 44 8
        71 3 13 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3110 ordered_query2956
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 44 28 8
        34 1 37 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3126 ordered_query1884
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1495 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0546_1587 :
    rowColumnCheck integerGrams directData pair0546 1587 = true := by
  apply row_decoded_column integerGrams directData pair0546 pair1587
    1587 pair_query1587.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0546 pair1587
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0546 pair1587
      8 46 30 42 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0546.permutations pair_query1587.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0546 pair1587
        546 1587 101 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0546 pair_query1587
        holo_map101 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 30 42 46
        100 2 1 5 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0566 ordered_query2860
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 42 30 46
        1 1 5 9 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0578 ordered_query2056
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 30 42 8
        1 1 19 15 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3112 ordered_query2822
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0775 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 42 30 8
        100 2 14 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3124 ordered_query2018
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0402 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0546_1726 :
    rowColumnCheck integerGrams directData pair0546 1726 = true := by
  apply row_decoded_column integerGrams directData pair0546 pair1726
    1726 pair_query1726.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0546 pair1726
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0546 pair1726
      8 46 34 43 0
      0 0 0 0
      pair_query0546.permutations pair_query1726.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0546 pair1726
        546 1726 101 3 0 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0546 pair_query1726
        holo_map101 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 34 43 46
        96 2 8 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0570 ordered_query2927
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 43 34 46
        5 2 8 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0579 ordered_query2324
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 34 43 8
        5 2 16 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3116 ordered_query2889
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0467 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 43 34 8
        96 2 14 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3125 ordered_query2286
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0411 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0546_1752 :
    rowColumnCheck integerGrams directData pair0546 1752 = true := by
  apply row_decoded_column integerGrams directData pair0546 pair1752
    1752 pair_query1752.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0546 pair1752
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0546 pair1752
      8 46 35 37 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0546.permutations pair_query1752.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0546 pair1752
        546 1752 101 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0546 pair_query1752
        holo_map101 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 35 37 46
        32 1 5 7 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0571 ordered_query2525
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0207 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 37 35 46
        69 2 1 7 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0573 ordered_query2391
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 35 37 8
        69 2 16 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3117 ordered_query2487
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0458 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 37 35 8
        32 1 17 15 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3119 ordered_query2353
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0695 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0546_1787 :
    rowColumnCheck integerGrams directData pair0546 1787 = true := by
  apply row_decoded_column integerGrams directData pair0546 pair1787
    1787 pair_query1787.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0546 pair1787
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0546 pair1787
      8 46 36 41 0
      0 0 0 0
      pair_query0546.permutations pair_query1787.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0546 pair1787
        546 1787 101 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0546 pair_query1787
        holo_map101 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 36 41 46
        36 2 8 5 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0572 ordered_query2793
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 41 36 46
        65 2 8 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0577 ordered_query2458
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 36 41 8
        65 2 16 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3118 ordered_query2755
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0467 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 41 36 8
        36 2 14 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3123 ordered_query2420
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0411 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0546_2172 :
    rowColumnCheck integerGrams directData pair0546 2172 = true := by
  apply row_decoded_column integerGrams directData pair0546 pair2172
    2172 pair_query2172.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0546 pair2172
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0546 pair2172
      8 46 52 66 0
      0 0 0 0
      pair_query0546.permutations pair_query2172.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0546 pair2172
        546 2172 101 3 0 7 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0546 pair_query2172
        holo_map101 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 52 66 46
        17 1 5 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0588 ordered_query4468
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 66 52 46
        116 3 0 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0602 ordered_query3530
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 52 66 8
        116 3 17 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3134 ordered_query4430
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 66 52 8
        17 1 29 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3148 ordered_query3492
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1175 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0546_2218 :
    rowColumnCheck integerGrams directData pair0546 2218 = true := by
  apply row_decoded_column integerGrams directData pair0546 pair2218
    2218 pair_query2218.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0546 pair2218
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0546 pair2218
      8 46 56 62 0
      0 0 0 0
      pair_query0546.permutations pair_query2218.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0546 pair2218
        546 2218 101 3 0 8 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0546 pair_query2218
        holo_map101 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 56 62 46
        117 3 0 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0592 ordered_query4200
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 62 56 46
        16 1 5 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0598 ordered_query3798
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 56 62 8
        16 1 39 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3138 ordered_query4162
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1575 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 62 56 8
        117 3 15 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3144 ordered_query3760
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0547_0052 :
    rowColumnCheck integerGrams directData pair0547 52 = true := by
  apply row_decoded_column integerGrams directData pair0547 pair0052
    52 pair_query0052.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0547 pair0052
    23865452385123749400000000000 0 4
    (67398836537597635182308316120 + ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0547 pair0052
      8 47 0 52 67398836537597635182308316120
      (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110)
      pair_query0547.permutations pair_query0052.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0547 pair0052
        547 52 85 2 1 0 14
        1 1 67398836537597635182308316120 67398836537597635182308316120
        _ _ IntegerQuarticData.holo2 pair_query0547 pair_query0052
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 0 52 47
        68 1 10 18 40
        1 1 (-39631453122590399246896669950) (-39631453122590399246896669950) IntegerQuarticData.mixed1
        ordered_query0536 ordered_query3531
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0418 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 52 0 47
        17 1 5 0 40
        1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1
        ordered_query0588 ordered_query0047
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 0 52 8
        17 1 10 15 40
        1 1 (-39631453122590399246896669950) (-39631453122590399246896669950) IntegerQuarticData.mixed1
        ordered_query3149 ordered_query3492
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0415 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 52 0 8
        68 1 8 0 40
        1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1
        ordered_query3201 ordered_query0008
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0320 (by decide +kernel))
  · exact scalar030_05

theorem coefficient_0547_0311 :
    rowColumnCheck integerGrams directData pair0547 311 = true := by
  apply row_decoded_column integerGrams directData pair0547 pair0311
    311 pair_query0311.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0547 pair0311
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0547 pair0311
      8 47 4 53 0
      0 0 0 0
      pair_query0547.permutations pair_query0311.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0547 pair0311
        547 311 85 2 1 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0547 pair_query0311
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 4 53 47
        64 1 20 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0540 ordered_query3598
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0818 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 53 4 47
        21 2 8 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0589 ordered_query0315
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 4 53 8
        21 2 10 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3153 ordered_query3559
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 53 4 8
        64 1 8 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3202 ordered_query0276
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0350 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0547_0547 :
    rowColumnCheck integerGrams directData pair0547 547 = true := by
  apply row_decoded_column integerGrams directData pair0547 pair0547
    547 pair_query0547.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0547 pair0547
    23865452385123749400000000000 16 4
    (59470379323669476077822786880 + (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0547 pair0547
      8 47 8 47 59470379323669476077822786880
      47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960
      pair_query0547.permutations pair_query0547.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0547 pair0547
        547 547 85 2 1 1 14
        1 1 59470379323669476077822786880 59470379323669476077822786880
        _ _ IntegerQuarticData.holo2 pair_query0547 pair_query0547
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 8 47 47
        0 0 8 47 67
        1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0
        ordered_query0544 ordered_query3196
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0583 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 47 8 47
        85 2 1 1 28
        1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2
        ordered_query0583 ordered_query0583
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 8 47 8
        85 2 10 10 28
        1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2
        ordered_query3157 ordered_query3157
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0290 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 47 8 8
        0 0 47 8 67
        1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0
        ordered_query3196 ordered_query0544
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3157 (by decide +kernel))
  · exact scalar030_07

theorem coefficient_0547_0606 :
    rowColumnCheck integerGrams directData pair0547 606 = true := by
  apply row_decoded_column integerGrams directData pair0547 pair0606
    606 pair_query0606.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0547 pair0606
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0547 pair0606
      8 47 9 48 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0547.permutations pair_query0606.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0547 pair0606
        547 606 85 2 1 2 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0547 pair_query0606
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 9 48 47
        8 1 2 18 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0545 ordered_query3263
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 48 9 47
        93 3 1 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0584 ordered_query0650
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 9 48 8
        93 3 7 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3158 ordered_query3224
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 48 9 8
        8 1 8 12 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3197 ordered_query0611
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0332 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0547_0664 :
    rowColumnCheck integerGrams directData pair0547 664 = true := by
  apply row_decoded_column integerGrams directData pair0547 pair0664
    664 pair_query0664.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0547 pair0664
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0547 pair0664
      8 47 10 49 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0547.permutations pair_query0664.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0547 pair0664
        547 664 85 2 1 3 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0547 pair_query0664
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 10 49 47
        136 1 2 18 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0546 ordered_query3330
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 49 10 47
        221 3 1 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0585 ordered_query0717
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 10 49 8
        221 3 7 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3159 ordered_query3291
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 49 10 8
        136 1 8 12 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3198 ordered_query0678
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0332 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0547_0721 :
    rowColumnCheck integerGrams directData pair0547 721 = true := by
  apply row_decoded_column integerGrams directData pair0547 pair0721
    721 pair_query0721.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0547 pair0721
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0547 pair0721
      8 47 11 50 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0547.permutations pair_query0721.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0547 pair0721
        547 721 85 2 1 4 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0547 pair_query0721
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 11 50 47
        128 1 2 18 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0547 ordered_query3397
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 50 11 47
        213 3 1 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0586 ordered_query0784
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 11 50 8
        213 3 7 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3160 ordered_query3358
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 50 11 8
        128 1 8 12 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3199 ordered_query0745
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0332 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0547_0777 :
    rowColumnCheck integerGrams directData pair0547 777 = true := by
  apply row_decoded_column integerGrams directData pair0547 pair0777
    777 pair_query0777.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0547 pair0777
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0547 pair0777
      8 47 12 51 0
      0 0 0 0
      pair_query0547.permutations pair_query0777.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0547 pair0777
        547 777 85 2 1 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0547 pair_query0777
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 12 51 47
        4 1 20 18 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0548 ordered_query3464
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0818 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 51 12 47
        81 2 8 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0587 ordered_query0851
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 12 51 8
        81 2 10 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3161 ordered_query3425
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 51 12 8
        4 1 8 30 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3200 ordered_query0812
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0350 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0547_1230 :
    rowColumnCheck integerGrams directData pair0547 1230 = true := by
  apply row_decoded_column integerGrams directData pair0547 pair1230
    1230 pair_query1230.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0547 pair1230
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0547 pair1230
      8 47 21 54 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0547.permutations pair_query1230.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0547 pair1230
        547 1230 85 2 1 5 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0547 pair_query1230
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 21 54 47
        2 1 5 18 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0557 ordered_query3665
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0218 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 54 21 47
        87 3 0 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0590 ordered_query1454
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 21 54 8
        87 3 7 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3170 ordered_query3626
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 54 21 8
        2 1 8 15 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3203 ordered_query1415
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0335 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0547_1525 :
    rowColumnCheck integerGrams directData pair0547 1525 = true := by
  apply row_decoded_column integerGrams directData pair0547 pair1525
    1525 pair_query1525.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0547 pair1525
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0547 pair1525
      8 47 28 55 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0547.permutations pair_query1525.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0547 pair1525
        547 1525 85 2 1 6 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0547 pair_query1525
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 28 55 47
        34 1 5 18 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0564 ordered_query3732
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0218 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 55 28 47
        119 3 0 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0591 ordered_query1923
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 28 55 8
        119 3 7 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3177 ordered_query3693
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 55 28 8
        34 1 8 15 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3204 ordered_query1884
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0335 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0547_1771 :
    rowColumnCheck integerGrams directData pair0547 1771 = true := by
  apply row_decoded_column integerGrams directData pair0547 pair1771
    1771 pair_query1771.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0547 pair1771
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0547 pair1771
      8 47 35 56 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0547.permutations pair_query1771.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0547 pair1771
        547 1771 85 2 1 7 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0547 pair_query1771
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 35 56 47
        32 1 5 18 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0571 ordered_query3799
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0218 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 56 35 47
        117 3 0 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0592 ordered_query2392
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 35 56 8
        117 3 7 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3184 ordered_query3760
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 56 35 8
        32 1 8 15 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3205 ordered_query2353
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0335 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0547_1838 :
    rowColumnCheck integerGrams directData pair0547 1838 = true := by
  apply row_decoded_column integerGrams directData pair0547 pair1838
    1838 pair_query1838.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0547 pair1838
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0547 pair1838
      8 47 37 62 0
      0 0 0 0
      pair_query0547.permutations pair_query1838.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0547 pair1838
        547 1838 85 2 1 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0547 pair_query1838
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 37 62 47
        69 2 1 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0573 ordered_query4201
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 62 37 47
        16 1 5 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0598 ordered_query2526
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 37 62 8
        16 1 20 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3186 ordered_query4162
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0815 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 62 37 8
        69 2 20 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3211 ordered_query2487
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0570 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
