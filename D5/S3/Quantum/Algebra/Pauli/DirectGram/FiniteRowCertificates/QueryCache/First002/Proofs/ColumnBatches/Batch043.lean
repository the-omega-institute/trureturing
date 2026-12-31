/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First002/Proofs/ColumnBatches/Batch043
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First002/Proofs/ColumnBatches/Batch043.coefficient_0193_0559
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Entries002Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Ordered002Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Ordered006Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Ordered008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Ordered009Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Ordered010Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Ordered011Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Ordered013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Ordered014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.MapsAndSupport041
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Pairs041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Pairs041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Pairs041Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.MapsAndSupport042
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Pairs042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Pairs042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Pairs042Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.MapsAndSupport043
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0193_0559 :
    rowColumnCheck integerGrams directData pair0193 559 = true := by
  apply row_decoded_column integerGrams directData pair0193 pair0559
    559 pair_query0559.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0193 pair0559
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0193 pair0559
      2 62 8 59 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0193.permutations pair_query0559.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0193 pair0559
        193 559 220 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0193 pair_query0559
        holo_map220 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 8 59 62
        204 2 1 7 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0142 ordered_query4015
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 59 8 62
        16 1 2 5 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0193 ordered_query0598
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 8 59 2
        16 1 15 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4162 ordered_query3955
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0612 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 59 8 2
        204 2 16 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4213 ordered_query0538
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0458 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0193_0618 :
    rowColumnCheck integerGrams directData pair0193 618 = true := by
  apply row_decoded_column integerGrams directData pair0193 pair0618
    618 pair_query0618.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0193 pair0618
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0193 pair0618
      2 62 9 60 0
      0 0 0 0
      pair_query0193.permutations pair_query0618.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0193 pair0618
        193 618 220 3 0 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0193 pair_query0618
        holo_map220 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 9 60 62
        196 2 8 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0143 ordered_query4082
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 60 9 62
        24 2 8 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0194 ordered_query0665
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 9 60 2
        24 2 12 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4163 ordered_query4022
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0355 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 60 9 2
        196 2 16 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4214 ordered_query0605
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0467 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0193_0672 :
    rowColumnCheck integerGrams directData pair0193 672 = true := by
  apply row_decoded_column integerGrams directData pair0193 pair0672
    672 pair_query0672.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0193 pair0672
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0193 pair0672
      2 62 10 57 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0193.permutations pair_query0672.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0193 pair0672
        193 672 220 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0193 pair_query0672
        holo_map220 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 10 57 62
        68 1 2 9 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0144 ordered_query3881
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 57 10 62
        152 2 1 3 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0191 ordered_query0732
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 10 57 2
        152 2 12 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4164 ordered_query3821
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0346 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 57 10 2
        68 1 19 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4211 ordered_query0672
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0772 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0193_0729 :
    rowColumnCheck integerGrams directData pair0193 729 = true := by
  apply row_decoded_column integerGrams directData pair0193 pair0729
    729 pair_query0729.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0193 pair0729
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0193 pair0729
      2 62 11 58 0
      0 0 0 0
      pair_query0193.permutations pair_query0729.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0193 pair0729
        193 729 220 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0193 pair_query0729
        holo_map220 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 11 58 62
        76 2 8 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0145 ordered_query3948
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 58 11 62
        144 2 8 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0192 ordered_query0799
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 11 58 2
        144 2 12 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4165 ordered_query3888
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0355 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 58 11 2
        76 2 16 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4212 ordered_query0739
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0467 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0193_0894 :
    rowColumnCheck integerGrams directData pair0193 894 = true := by
  apply row_decoded_column integerGrams directData pair0193 pair0894
    894 pair_query0894.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0193 pair0894
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0193 pair0894
      2 62 14 61 0
      0 0 0 0
      pair_query0193.permutations pair_query0894.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0193 pair0894
        193 894 220 3 0 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0193 pair_query0894
        holo_map220 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 14 61 62
        64 1 2 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0148 ordered_query4149
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 61 14 62
        156 3 0 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0195 ordered_query1000
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 14 61 2
        156 3 12 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4168 ordered_query4089
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 61 14 2
        64 1 29 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4215 ordered_query0940
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1172 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0193_1885 :
    rowColumnCheck integerGrams directData pair0193 1885 = true := by
  apply row_decoded_column integerGrams directData pair0193 pair1885
    1885 pair_query1885.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0193 pair1885
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0193 pair1885
      2 62 39 52 0
      0 0 0 0
      pair_query0193.permutations pair_query1885.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0193 pair1885
        193 1885 220 3 0 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0193 pair_query1885
        holo_map220 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 39 52 62
        1 1 2 25 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0173 ordered_query3546
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 52 39 62
        221 3 0 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0186 ordered_query2675
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 39 52 2
        221 3 17 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4193 ordered_query3486
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 52 39 2
        1 1 35 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4206 ordered_query2615
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1412 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0193_1960 :
    rowColumnCheck integerGrams directData pair0193 1960 = true := by
  apply row_decoded_column integerGrams directData pair0193 pair1960
    1960 pair_query1960.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0193 pair1960
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0193 pair1960
      2 62 42 49 0
      0 0 0 0
      pair_query0193.permutations pair_query1960.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0193 pair1960
        193 1960 220 3 0 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0193 pair_query1960
        holo_map220 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 42 49 62
        205 3 0 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0176 ordered_query3345
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 49 42 62
        17 1 2 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0183 ordered_query2876
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 42 49 2
        17 1 35 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4196 ordered_query3285
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1412 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 49 42 2
        205 3 17 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4203 ordered_query2816
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0194_0194 :
    rowColumnCheck integerGrams directData pair0194 194 = true := by
  apply row_decoded_column integerGrams directData pair0194 pair0194
    194 pair_query0194.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0194 pair0194
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0194 pair0194
      2 63 2 63 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0194.permutations pair_query0194.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0194 pair0194
        194 194 216 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0194 pair_query0194
        holo_map216 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 2 63 63
        0 0 2 63 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0136 ordered_query4284
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0197 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 63 2 63
        216 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0197 ordered_query0197
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 2 63 2
        216 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query4223 ordered_query4223
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 63 2 2
        0 0 63 2 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query4284 ordered_query0136
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4223 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0194_0443 :
    rowColumnCheck integerGrams directData pair0194 443 = true := by
  apply row_decoded_column integerGrams directData pair0194 pair0443
    443 pair_query0443.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0194 pair0443
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0194 pair0443
      2 63 6 62 0
      0 0 0 0
      pair_query0194.permutations pair_query0443.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0194 pair0443
        194 443 216 3 0 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0194 pair_query0443
        holo_map216 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 6 62 63
        4 1 2 29 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0140 ordered_query4217
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 62 6 63
        220 3 0 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0196 ordered_query0465
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 6 62 2
        220 3 13 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4227 ordered_query4156
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 62 6 2
        4 1 39 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4283 ordered_query0404
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1572 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0194_0676 :
    rowColumnCheck integerGrams directData pair0194 676 = true := by
  apply row_decoded_column integerGrams directData pair0194 pair0676
    676 pair_query0676.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0194 pair0676
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0194 pair0676
      2 63 10 61 0
      0 0 0 0
      pair_query0194.permutations pair_query0676.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0194 pair0676
        194 676 216 3 0 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0194 pair_query0676
        holo_map216 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 10 61 63
        68 1 2 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0144 ordered_query4150
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 61 10 63
        156 3 0 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0195 ordered_query0733
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 10 61 2
        156 3 13 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4231 ordered_query4089
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 61 10 2
        68 1 39 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4282 ordered_query0672
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1572 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0194_0785 :
    rowColumnCheck integerGrams directData pair0194 785 = true := by
  apply row_decoded_column integerGrams directData pair0194 pair0785
    785 pair_query0785.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0194 pair0785
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0194 pair0785
      2 63 12 59 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0194.permutations pair_query0785.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0194 pair0785
        194 785 216 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0194 pair_query0785
        holo_map216 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 12 59 63
        200 2 1 7 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0146 ordered_query4016
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 59 12 63
        16 1 2 6 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0193 ordered_query0867
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 12 59 2
        16 1 16 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4233 ordered_query3955
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0652 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 59 12 2
        200 2 16 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4280 ordered_query0806
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0458 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0194_0840 :
    rowColumnCheck integerGrams directData pair0194 840 = true := by
  apply row_decoded_column integerGrams directData pair0194 pair0840
    840 pair_query0840.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0194 pair0840
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0194 pair0840
      2 63 13 60 0
      0 0 0 0
      pair_query0194.permutations pair_query0840.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0194 pair0840
        194 840 216 3 0 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0194 pair_query0840
        holo_map216 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 13 60 63
        192 2 8 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0147 ordered_query4083
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 60 13 63
        24 2 8 4 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0194 ordered_query0934
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 13 60 2
        24 2 13 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4234 ordered_query4022
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0383 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 60 13 2
        192 2 16 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4281 ordered_query0873
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0467 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0194_0890 :
    rowColumnCheck integerGrams directData pair0194 890 = true := by
  apply row_decoded_column integerGrams directData pair0194 pair0890
    890 pair_query0890.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0194 pair0890
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0194 pair0890
      2 63 14 57 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0194.permutations pair_query0890.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0194 pair0890
        194 890 216 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0194 pair_query0890
        holo_map216 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 14 57 63
        64 1 2 9 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0148 ordered_query3882
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 57 14 63
        152 2 1 4 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0191 ordered_query1001
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 14 57 2
        152 2 13 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4235 ordered_query3821
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0374 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 57 14 2
        64 1 19 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4278 ordered_query0940
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0772 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0194_0943 :
    rowColumnCheck integerGrams directData pair0194 943 = true := by
  apply row_decoded_column integerGrams directData pair0194 pair0943
    943 pair_query0943.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0194 pair0943
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0194 pair0943
      2 63 15 58 0
      0 0 0 0
      pair_query0194.permutations pair_query0943.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0194 pair0943
        194 943 216 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0194 pair_query0943
        holo_map216 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 15 58 63
        72 2 8 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0149 ordered_query3949
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 58 15 63
        144 2 8 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0192 ordered_query1068
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 15 58 2
        144 2 13 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4236 ordered_query3888
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0383 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 58 15 2
        72 2 16 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4279 ordered_query1007
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0467 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0194_1886 :
    rowColumnCheck integerGrams directData pair0194 1886 = true := by
  apply row_decoded_column integerGrams directData pair0194 pair1886
    1886 pair_query1886.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0194 pair1886
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0194 pair1886
      2 63 39 53 0
      0 0 0 0
      pair_query0194.permutations pair_query1886.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0194 pair1886
        194 1886 216 3 0 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0194 pair_query1886
        holo_map216 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 39 53 63
        1 1 2 26 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0173 ordered_query3614
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0106 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 53 39 63
        217 3 0 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0187 ordered_query2676
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 39 53 2
        217 3 17 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4260 ordered_query3553
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 53 39 2
        1 1 36 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4274 ordered_query2615
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1452 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0194_1984 :
    rowColumnCheck integerGrams directData pair0194 1984 = true := by
  apply row_decoded_column integerGrams directData pair0194 pair1984
    1984 pair_query1984.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0194 pair1984
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0194 pair1984
      2 63 43 49 0
      0 0 0 0
      pair_query0194.permutations pair_query1984.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0194 pair1984
        194 1984 216 3 0 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0194 pair_query1984
        holo_map216 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 43 49 63
        201 3 0 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0177 ordered_query3346
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 49 43 63
        17 1 2 26 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0183 ordered_query2944
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0106 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 43 49 2
        17 1 36 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4264 ordered_query3285
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1452 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 49 43 2
        201 3 17 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4270 ordered_query2883
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0195_0195 :
    rowColumnCheck integerGrams directData pair0195 195 = true := by
  apply row_decoded_column integerGrams directData pair0195 pair0195
    195 pair_query0195.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0195 pair0195
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0195 pair0195
      2 64 2 64 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0195.permutations pair_query0195.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0195 pair0195
        195 195 154 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0195 pair_query0195
        holo_map154 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 2 64 64
        0 0 2 64 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0136 ordered_query4352
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0198 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 64 2 64
        154 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0198 ordered_query0198
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 2 64 2
        154 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query4290 ordered_query4290
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 64 2 2
        0 0 64 2 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query4352 ordered_query0136
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4290 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0195_0995 :
    rowColumnCheck integerGrams directData pair0195 995 = true := by
  apply row_decoded_column integerGrams directData pair0195 pair0995
    995 pair_query0995.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0195 pair0995
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0195 pair0995
      2 64 16 59 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0195.permutations pair_query0995.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0195 pair0995
        195 995 154 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0195 pair_query0995
        holo_map154 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 16 59 64
        138 2 1 7 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0150 ordered_query4017
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 59 16 64
        16 1 2 7 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0193 ordered_query1136
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 16 59 2
        16 1 17 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4304 ordered_query3955
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0692 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 59 16 2
        138 2 16 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4347 ordered_query1074
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0458 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0195_1046 :
    rowColumnCheck integerGrams directData pair0195 1046 = true := by
  apply row_decoded_column integerGrams directData pair0195 pair1046
    1046 pair_query1046.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0195 pair1046
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0195 pair1046
      2 64 17 60 0
      0 0 0 0
      pair_query0195.permutations pair_query1046.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0195 pair1046
        195 1046 154 3 0 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0195 pair_query1046
        holo_map154 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 17 60 64
        130 2 8 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0151 ordered_query4084
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 60 17 64
        24 2 8 5 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0194 ordered_query1203
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 17 60 2
        24 2 14 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4305 ordered_query4022
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0411 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 60 17 2
        130 2 16 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4348 ordered_query1141
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0467 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
