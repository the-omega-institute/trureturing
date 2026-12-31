/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First008/Proofs/ColumnBatches/Batch002
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First008/Proofs/ColumnBatches/Batch002.coefficient_0555_1317
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Ordered013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Ordered014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Entries022Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Scalars057
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0555_1317 :
    rowColumnCheck integerGrams directData pair0555 1317 = true := by
  apply row_decoded_column integerGrams directData pair0555 pair1317
    1317 pair_query1317.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0555 pair1317
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0555 pair1317
      8 55 23 52 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0555.permutations pair_query1317.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0555 pair1317
        555 1317 119 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0555 pair_query1317
        holo_map119 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 23 52 55
        102 2 1 6 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0559 ordered_query3539
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 52 23 55
        17 1 5 8 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0588 ordered_query1596
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0208 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 23 52 8
        17 1 18 15 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3708 ordered_query3492
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0735 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 52 23 8
        102 2 15 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3737 ordered_query1549
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0430 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0555_1484 :
    rowColumnCheck integerGrams directData pair0555 1484 = true := by
  apply row_decoded_column integerGrams directData pair0555 pair1484
    1484 pair_query1484.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0555 pair1484
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0555 pair1484
      8 55 27 53 0
      0 0 0 0
      pair_query0555.permutations pair_query1484.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0555 pair1484
        555 1484 119 3 0 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0555 pair_query1484
        holo_map119 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 27 53 55
        98 2 8 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0563 ordered_query3606
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 53 27 55
        21 2 8 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0589 ordered_query1864
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 27 53 8
        21 2 15 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3712 ordered_query3559
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0439 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 53 27 8
        98 2 15 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3738 ordered_query1817
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0439 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0555_1517 :
    rowColumnCheck integerGrams directData pair0555 1517 = true := by
  apply row_decoded_column integerGrams directData pair0555 pair1517
    1517 pair_query1517.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0555 pair1517
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0555 pair1517
      8 55 28 47 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0555.permutations pair_query1517.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0555 pair1517
        555 1517 119 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0555 pair_query1517
        holo_map119 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 28 47 55
        34 1 5 8 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0564 ordered_query3204
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0208 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 47 28 55
        85 2 1 6 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0583 ordered_query1931
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 28 47 8
        85 2 15 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3713 ordered_query3157
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0430 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 47 28 8
        34 1 18 15 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3732 ordered_query1884
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0735 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0555_1559 :
    rowColumnCheck integerGrams directData pair0555 1559 = true := by
  apply row_decoded_column integerGrams directData pair0555 pair1559
    1559 pair_query1559.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0555 pair1559
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0555 pair1559
      8 55 29 51 0
      0 0 0 0
      pair_query0555.permutations pair_query1559.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0555 pair1559
        555 1559 119 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0555 pair_query1559
        holo_map119 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 29 51 55
        38 2 8 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0565 ordered_query3472
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 51 29 55
        81 2 8 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0587 ordered_query1998
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 29 51 8
        81 2 15 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3714 ordered_query3425
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0439 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 51 29 8
        38 2 15 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3736 ordered_query1951
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0439 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0555_1769 :
    rowColumnCheck integerGrams directData pair0555 1769 = true := by
  apply row_decoded_column integerGrams directData pair0555 pair1769
    1769 pair_query1769.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0555 pair1769
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0555 pair1769
      8 55 35 54 0
      0 0 0 0
      pair_query0555.permutations pair_query1769.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0555 pair1769
        555 1769 119 3 0 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0555 pair_query1769
        holo_map119 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 35 54 55
        32 1 5 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0571 ordered_query3673
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 54 35 55
        87 3 0 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0590 ordered_query2400
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 35 54 8
        87 3 12 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3720 ordered_query3626
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 54 35 8
        32 1 28 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3739 ordered_query2353
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1135 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0555_1976 :
    rowColumnCheck integerGrams directData pair0555 1976 = true := by
  apply row_decoded_column integerGrams directData pair0555 pair1976
    1976 pair_query1976.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0555 pair1976
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0555 pair1976
      8 55 42 65 0
      0 0 0 0
      pair_query0555.permutations pair_query1976.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0555 pair1976
        555 1976 119 3 0 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0555 pair_query1976
        holo_map119 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 42 65 55
        1 1 5 38 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0578 ordered_query4410
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 65 42 55
        118 3 0 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0601 ordered_query2869
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 42 65 8
        118 3 15 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3727 ordered_query4363
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 65 42 8
        1 1 28 15 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3750 ordered_query2822
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1135 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0555_2042 :
    rowColumnCheck integerGrams directData pair0555 2042 = true := by
  apply row_decoded_column integerGrams directData pair0555 pair2042
    2042 pair_query2042.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0555 pair2042
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0555 pair2042
      8 55 45 62 0
      0 0 0 0
      pair_query0555.permutations pair_query2042.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0555 pair2042
        555 2042 119 3 0 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0555 pair_query2042
        holo_map119 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 45 62 55
        103 3 0 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0581 ordered_query4209
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 62 45 55
        16 1 5 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0598 ordered_query3070
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 45 62 8
        16 1 28 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3730 ordered_query4162
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 62 45 8
        103 3 15 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3747 ordered_query3023
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0556_0556 :
    rowColumnCheck integerGrams directData pair0556 556 = true := by
  apply row_decoded_column integerGrams directData pair0556 pair0556
    556 pair_query0556.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0556 pair0556
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0556 pair0556
      8 56 8 56 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0556.permutations pair_query0556.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0556 pair0556
        556 556 117 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0556 pair_query0556
        holo_map117 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 8 56 56
        0 0 8 56 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0544 ordered_query3808
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0592 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 56 8 56
        117 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0592 ordered_query0592
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 8 56 8
        117 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query3760 ordered_query3760
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 56 8 8
        0 0 56 8 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3808 ordered_query0544
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3760 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0556_1231 :
    rowColumnCheck integerGrams directData pair0556 1231 = true := by
  apply row_decoded_column integerGrams directData pair0556 pair1231
    1231 pair_query1231.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0556 pair1231
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0556 pair1231
      8 56 21 55 0
      0 0 0 0
      pair_query0556.permutations pair_query1231.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0556 pair1231
        556 1231 117 3 0 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0556 pair_query1231
        holo_map117 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 21 55 56
        2 1 5 28 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0557 ordered_query3741
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 55 21 56
        119 3 0 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0591 ordered_query1463
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 21 55 8
        119 3 13 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3773 ordered_query3693
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 55 21 8
        2 1 38 15 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3807 ordered_query1415
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1535 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0556_1524 :
    rowColumnCheck integerGrams directData pair0556 1524 = true := by
  apply row_decoded_column integerGrams directData pair0556 pair1524
    1524 pair_query1524.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0556 pair1524
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0556 pair1524
      8 56 28 54 0
      0 0 0 0
      pair_query0556.permutations pair_query1524.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0556 pair1524
        556 1524 117 3 0 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0556 pair_query1524
        holo_map117 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 28 54 56
        34 1 5 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0564 ordered_query3674
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 54 28 56
        87 3 0 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0590 ordered_query1932
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 28 54 8
        87 3 13 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3780 ordered_query3626
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 54 28 8
        34 1 38 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3806 ordered_query1884
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1535 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0556_1597 :
    rowColumnCheck integerGrams directData pair0556 1597 = true := by
  apply row_decoded_column integerGrams directData pair0556 pair1597
    1597 pair_query1597.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0556 pair1597
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0556 pair1597
      8 56 30 52 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0556.permutations pair_query1597.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0556 pair1597
        556 1597 117 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0556 pair_query1597
        holo_map117 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 30 52 56
        100 2 1 6 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0566 ordered_query3540
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 52 30 56
        17 1 5 9 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0588 ordered_query2066
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 30 52 8
        17 1 19 15 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3782 ordered_query3492
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0775 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 52 30 8
        100 2 15 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3804 ordered_query2018
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0430 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0556_1736 :
    rowColumnCheck integerGrams directData pair0556 1736 = true := by
  apply row_decoded_column integerGrams directData pair0556 pair1736
    1736 pair_query1736.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0556 pair1736
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0556 pair1736
      8 56 34 53 0
      0 0 0 0
      pair_query0556.permutations pair_query1736.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0556 pair1736
        556 1736 117 3 0 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0556 pair_query1736
        holo_map117 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 34 53 56
        96 2 8 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0570 ordered_query3607
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 53 34 56
        21 2 8 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0589 ordered_query2334
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 34 53 8
        21 2 16 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3786 ordered_query3559
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0467 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 53 34 8
        96 2 15 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3805 ordered_query2286
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0439 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0556_1762 :
    rowColumnCheck integerGrams directData pair0556 1762 = true := by
  apply row_decoded_column integerGrams directData pair0556 pair1762
    1762 pair_query1762.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0556 pair1762
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0556 pair1762
      8 56 35 47 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0556.permutations pair_query1762.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0556 pair1762
        556 1762 117 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0556 pair_query1762
        holo_map117 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 35 47 56
        32 1 5 8 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0571 ordered_query3205
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0208 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 47 35 56
        85 2 1 7 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0583 ordered_query2401
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 35 47 8
        85 2 16 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3787 ordered_query3157
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0458 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 47 35 8
        32 1 18 15 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3799 ordered_query2353
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0735 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0556_1797 :
    rowColumnCheck integerGrams directData pair0556 1797 = true := by
  apply row_decoded_column integerGrams directData pair0556 pair1797
    1797 pair_query1797.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0556 pair1797
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0556 pair1797
      8 56 36 51 0
      0 0 0 0
      pair_query0556.permutations pair_query1797.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0556 pair1797
        556 1797 117 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0556 pair_query1797
        holo_map117 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 36 51 56
        36 2 8 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0572 ordered_query3473
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 51 36 56
        81 2 8 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0587 ordered_query2468
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 36 51 8
        81 2 16 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3788 ordered_query3425
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0467 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 51 36 8
        36 2 15 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3803 ordered_query2420
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0439 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0556_1977 :
    rowColumnCheck integerGrams directData pair0556 1977 = true := by
  apply row_decoded_column integerGrams directData pair0556 pair1977
    1977 pair_query1977.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0556 pair1977
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0556 pair1977
      8 56 42 66 0
      0 0 0 0
      pair_query0556.permutations pair_query1977.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0556 pair1977
        556 1977 117 3 0 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0556 pair_query1977
        holo_map117 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 42 66 56
        1 1 5 39 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0578 ordered_query4478
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 66 42 56
        116 3 0 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0602 ordered_query2870
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 42 66 8
        116 3 15 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3794 ordered_query4430
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 66 42 8
        1 1 29 15 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3818 ordered_query2822
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1175 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0556_2063 :
    rowColumnCheck integerGrams directData pair0556 2063 = true := by
  apply row_decoded_column integerGrams directData pair0556 pair2063
    2063 pair_query2063.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0556 pair2063
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0556 pair2063
      8 56 46 62 0
      0 0 0 0
      pair_query0556.permutations pair_query2063.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0556 pair2063
        556 2063 117 3 0 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0556 pair_query2063
        holo_map117 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 46 62 56
        101 3 0 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0582 ordered_query4210
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 62 46 56
        16 1 5 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0598 ordered_query3138
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 46 62 8
        16 1 29 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3798 ordered_query4162
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 62 46 8
        101 3 15 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3814 ordered_query3090
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0557_0062 :
    rowColumnCheck integerGrams directData pair0557 62 = true := by
  apply row_decoded_column integerGrams directData pair0557 pair0062
    62 pair_query0062.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0557 pair0062
    23865452385123749400000000000 0 4
    (67398836537597635182308316120 + ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0557 pair0062
      8 57 0 62 67398836537597635182308316120
      (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110)
      pair_query0557.permutations pair_query0062.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0557 pair0062
        557 62 84 2 1 0 14
        1 1 67398836537597635182308316120 67398836537597635182308316120
        _ _ IntegerQuarticData.holo2 pair_query0557 pair_query0062
        holo_map084 holo_dim2 holo_nums2
        entry_holo2_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 0 62 57
        68 1 10 19 40
        1 1 (-39631453122590399246896669950) (-39631453122590399246896669950) IntegerQuarticData.mixed1
        ordered_query0536 ordered_query4211
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0419 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 62 0 57
        16 1 5 0 40
        1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1
        ordered_query0598 ordered_query0057
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 0 62 8
        16 1 10 15 40
        1 1 (-39631453122590399246896669950) (-39631453122590399246896669950) IntegerQuarticData.mixed1
        ordered_query3819 ordered_query4162
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0415 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 62 0 8
        68 1 9 0 40
        1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1
        ordered_query3881 ordered_query0008
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0360 (by decide +kernel))
  · exact scalar030_05

theorem coefficient_0557_0321 :
    rowColumnCheck integerGrams directData pair0557 321 = true := by
  apply row_decoded_column integerGrams directData pair0557 pair0321
    321 pair_query0321.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0557 pair0321
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0557 pair0321
      8 57 4 63 0
      0 0 0 0
      pair_query0557.permutations pair_query0321.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0557 pair0321
        557 321 84 2 1 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0557 pair_query0321
        holo_map084 holo_dim2 holo_nums2
        entry_holo2_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 4 63 57
        64 1 20 19 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0540 ordered_query4278
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0819 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 63 4 57
        20 2 8 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0599 ordered_query0325
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 4 63 8
        20 2 10 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3823 ordered_query4229
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 63 4 8
        64 1 9 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3882 ordered_query0276
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0390 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0557_0557 :
    rowColumnCheck integerGrams directData pair0557 557 = true := by
  apply row_decoded_column integerGrams directData pair0557 pair0557
    557 pair_query0557.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0557 pair0557
    23865452385123749400000000000 16 4
    (59470379323669476077822786880 + (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0557 pair0557
      8 57 8 57 59470379323669476077822786880
      47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960
      pair_query0557.permutations pair_query0557.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0557 pair0557
        557 557 84 2 1 1 14
        1 1 59470379323669476077822786880 59470379323669476077822786880
        _ _ IntegerQuarticData.holo2 pair_query0557 pair_query0557
        holo_map084 holo_dim2 holo_nums2
        entry_holo2_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 8 57 57
        0 0 8 57 67
        1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0
        ordered_query0544 ordered_query3876
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0593 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 57 8 57
        84 2 1 1 28
        1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2
        ordered_query0593 ordered_query0593
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 8 57 8
        84 2 10 10 28
        1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2
        ordered_query3827 ordered_query3827
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0290 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 57 8 8
        0 0 57 8 67
        1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0
        ordered_query3876 ordered_query0544
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3827 (by decide +kernel))
  · exact scalar030_07

theorem coefficient_0557_0616 :
    rowColumnCheck integerGrams directData pair0557 616 = true := by
  apply row_decoded_column integerGrams directData pair0557 pair0616
    616 pair_query0616.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0557 pair0616
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0557 pair0616
      8 57 9 58 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0557.permutations pair_query0616.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0557 pair0616
        557 616 84 2 1 2 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0557 pair_query0616
        holo_map084 holo_dim2 holo_nums2
        entry_holo2_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 9 58 57
        8 1 2 19 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0545 ordered_query3943
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 58 9 57
        92 3 1 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0594 ordered_query0660
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 9 58 8
        92 3 7 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3828 ordered_query3894
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 58 9 8
        8 1 9 12 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3877 ordered_query0611
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0372 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0557_0674 :
    rowColumnCheck integerGrams directData pair0557 674 = true := by
  apply row_decoded_column integerGrams directData pair0557 pair0674
    674 pair_query0674.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0557 pair0674
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0557 pair0674
      8 57 10 59 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0557.permutations pair_query0674.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0557 pair0674
        557 674 84 2 1 3 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0557 pair_query0674
        holo_map084 holo_dim2 holo_nums2
        entry_holo2_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 10 59 57
        136 1 2 19 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0546 ordered_query4010
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 59 10 57
        220 3 1 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0595 ordered_query0727
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 10 59 8
        220 3 7 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3829 ordered_query3961
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 59 10 8
        136 1 9 12 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3878 ordered_query0678
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0372 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0557_0731 :
    rowColumnCheck integerGrams directData pair0557 731 = true := by
  apply row_decoded_column integerGrams directData pair0557 pair0731
    731 pair_query0731.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0557 pair0731
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0557 pair0731
      8 57 11 60 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0557.permutations pair_query0731.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0557 pair0731
        557 731 84 2 1 4 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0557 pair_query0731
        holo_map084 holo_dim2 holo_nums2
        entry_holo2_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 11 60 57
        128 1 2 19 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0547 ordered_query4077
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 60 11 57
        212 3 1 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0596 ordered_query0794
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 11 60 8
        212 3 7 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3830 ordered_query4028
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 60 11 8
        128 1 9 12 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3879 ordered_query0745
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0372 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0557_0787 :
    rowColumnCheck integerGrams directData pair0557 787 = true := by
  apply row_decoded_column integerGrams directData pair0557 pair0787
    787 pair_query0787.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0557 pair0787
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0557 pair0787
      8 57 12 61 0
      0 0 0 0
      pair_query0557.permutations pair_query0787.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0557 pair0787
        557 787 84 2 1 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0557 pair_query0787
        holo_map084 holo_dim2 holo_nums2
        entry_holo2_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 12 61 57
        4 1 20 19 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0548 ordered_query4144
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0819 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 61 12 57
        80 2 8 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0597 ordered_query0861
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 12 61 8
        80 2 10 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3831 ordered_query4095
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 61 12 8
        4 1 9 30 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3880 ordered_query0812
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0390 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0557_1240 :
    rowColumnCheck integerGrams directData pair0557 1240 = true := by
  apply row_decoded_column integerGrams directData pair0557 pair1240
    1240 pair_query1240.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0557 pair1240
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0557 pair1240
      8 57 21 64 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0557.permutations pair_query1240.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0557 pair1240
        557 1240 84 2 1 5 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0557 pair_query1240
        holo_map084 holo_dim2 holo_nums2
        entry_holo2_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 21 64 57
        2 1 5 19 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0557 ordered_query4345
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0219 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 64 21 57
        86 3 0 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0600 ordered_query1464
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 21 64 8
        86 3 7 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3840 ordered_query4296
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 64 21 8
        2 1 9 15 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3883 ordered_query1415
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0375 (by decide +kernel))
  · exact scalar063_03

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0557_1535 :
    rowColumnCheck integerGrams directData pair0557 1535 = true := by
  apply row_decoded_column integerGrams directData pair0557 pair1535
    1535 pair_query1535.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0557 pair1535
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0557 pair1535
      8 57 28 65 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0557.permutations pair_query1535.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0557 pair1535
        557 1535 84 2 1 6 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0557 pair_query1535
        holo_map084 holo_dim2 holo_nums2
        entry_holo2_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 28 65 57
        34 1 5 19 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0564 ordered_query4412
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0219 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 65 28 57
        118 3 0 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0601 ordered_query1933
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 28 65 8
        118 3 7 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3847 ordered_query4363
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 65 28 8
        34 1 9 15 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3884 ordered_query1884
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0375 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0557_1781 :
    rowColumnCheck integerGrams directData pair0557 1781 = true := by
  apply row_decoded_column integerGrams directData pair0557 pair1781
    1781 pair_query1781.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0557 pair1781
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0557 pair1781
      8 57 35 66 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0557.permutations pair_query1781.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0557 pair1781
        557 1781 84 2 1 7 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0557 pair_query1781
        holo_map084 holo_dim2 holo_nums2
        entry_holo2_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 35 66 57
        32 1 5 19 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0571 ordered_query4479
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0219 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 66 35 57
        116 3 0 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0602 ordered_query2402
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 35 66 8
        116 3 7 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3854 ordered_query4430
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 66 35 8
        32 1 9 15 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3885 ordered_query2353
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0375 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0557_1828 :
    rowColumnCheck integerGrams directData pair0557 1828 = true := by
  apply row_decoded_column integerGrams directData pair0557 pair1828
    1828 pair_query1828.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0557 pair1828
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0557 pair1828
      8 57 37 52 0
      0 0 0 0
      pair_query0557.permutations pair_query1828.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0557 pair1828
        557 1828 84 2 1 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0557 pair_query1828
        holo_map084 holo_dim2 holo_nums2
        entry_holo2_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 37 52 57
        69 2 1 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0573 ordered_query3541
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 52 37 57
        17 1 5 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0588 ordered_query2536
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0220 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 37 52 8
        17 1 30 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3856 ordered_query3492
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1215 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 52 37 8
        69 2 24 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3871 ordered_query2487
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0682 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0557_1939 :
    rowColumnCheck integerGrams directData pair0557 1939 = true := by
  apply row_decoded_column integerGrams directData pair0557 pair1939
    1939 pair_query1939.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0557 pair1939
    23865452385123749400000000000 0 (-4)
    ((-48757056057902854962638029692) + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0557 pair1939
      8 57 41 53 (-48757056057902854962638029692)
      36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423
      pair_query0557.permutations pair_query1939.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0557 pair1939
        557 1939 84 2 1 13 14
        1 1 (-48757056057902854962638029692) (-48757056057902854962638029692)
        _ _ IntegerQuarticData.holo2 pair_query0557 pair_query1939
        holo_map084 holo_dim2 holo_nums2
        entry_holo2_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 41 53 57
        65 2 8 21 28
        (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0577 ordered_query3608
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 53 41 57
        21 2 8 21 28
        1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0589 ordered_query2804
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 41 53 8
        21 2 24 19 28
        (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query3860 ordered_query3559
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0691 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 53 41 8
        65 2 24 19 28
        1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query3872 ordered_query2755
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0691 (by decide +kernel))
  · exact scalar056_00

theorem coefficient_0557_1958 :
    rowColumnCheck integerGrams directData pair0557 1958 = true := by
  apply row_decoded_column integerGrams directData pair0557 pair1958
    1958 pair_query1958.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0557 pair1958
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0557 pair1958
      8 57 42 47 0
      0 0 0 0
      pair_query0557.permutations pair_query1958.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0557 pair1958
        557 1958 84 2 1 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0557 pair_query1958
        holo_map084 holo_dim2 holo_nums2
        entry_holo2_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 42 47 57
        1 1 5 20 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0578 ordered_query3206
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0220 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 47 42 57
        85 2 1 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0583 ordered_query2871
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 42 47 8
        85 2 24 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3861 ordered_query3157
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0682 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 47 42 8
        1 1 30 15 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3866 ordered_query2822
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1215 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0557_1986 :
    rowColumnCheck integerGrams directData pair0557 1986 = true := by
  apply row_decoded_column integerGrams directData pair0557 pair1986
    1986 pair_query1986.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0557 pair1986
    23865452385123749400000000000 0 4
    (48757056057902854962638029692 + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0557 pair1986
      8 57 43 51 48757056057902854962638029692
      (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423)
      pair_query0557.permutations pair_query1986.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0557 pair1986
        557 1986 84 2 1 12 14
        1 1 48757056057902854962638029692 48757056057902854962638029692
        _ _ IntegerQuarticData.holo2 pair_query0557 pair_query1986
        holo_map084 holo_dim2 holo_nums2
        entry_holo2_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 43 51 57
        5 2 8 21 28
        1 1 (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0579 ordered_query3474
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 51 43 57
        81 2 8 21 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0587 ordered_query2938
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 43 51 8
        81 2 24 19 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query3862 ordered_query3425
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0691 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 51 43 8
        5 2 24 19 28
        1 1 (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query3870 ordered_query2889
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0691 (by decide +kernel))
  · exact scalar056_12

theorem coefficient_0558_0128 :
    rowColumnCheck integerGrams directData pair0558 128 = true := by
  apply row_decoded_column integerGrams directData pair0558 pair0128
    128 pair_query0128.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0558 pair0128
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0558 pair0128
      8 58 1 62 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0558.permutations pair_query0128.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0558 pair0128
        558 128 92 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0558 pair_query0128
        holo_map092 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 1 62 58
        76 2 10 16 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0537 ordered_query4212
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 62 1 58
        16 1 5 1 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0598 ordered_query0125
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0201 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 1 62 8
        16 1 11 15 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3887 ordered_query4162
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0455 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 62 1 8
        76 2 7 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3948 ordered_query0075
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0197 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0558_0383 :
    rowColumnCheck integerGrams directData pair0558 383 = true := by
  apply row_decoded_column integerGrams directData pair0558 pair0383
    383 pair_query0383.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0558 pair0383
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0558 pair0383
      8 58 5 63 0
      0 0 0 0
      pair_query0558.permutations pair_query0383.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0558 pair0383
        558 383 92 3 1 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0558 pair_query0383
        holo_map092 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 5 63 58
        72 2 20 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0541 ordered_query4279
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0576 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 63 5 58
        20 2 8 2 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0599 ordered_query0393
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 5 63 8
        20 2 11 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3891 ordered_query4229
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0327 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 63 5 8
        72 2 7 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3949 ordered_query0343
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0221 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0558_0558 :
    rowColumnCheck integerGrams directData pair0558 558 = true := by
  apply row_decoded_column integerGrams directData pair0558 pair0558
    558 pair_query0558.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0558 pair0558
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0558 pair0558
      8 58 8 58 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0558.permutations pair_query0558.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0558 pair0558
        558 558 92 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0558 pair_query0558
        holo_map092 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 8 58 58
        0 0 8 58 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0544 ordered_query3944
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0594 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 58 8 58
        92 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0594 ordered_query0594
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 8 58 8
        92 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query3894 ordered_query3894
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 58 8 8
        0 0 58 8 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3944 ordered_query0544
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3894 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0558_0615 :
    rowColumnCheck integerGrams directData pair0558 615 = true := by
  apply row_decoded_column integerGrams directData pair0558 pair0615
    615 pair_query0615.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0558 pair0615
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0558 pair0615
      8 58 9 57 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0558.permutations pair_query0615.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0558 pair0615
        558 615 92 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0558 pair_query0615
        holo_map092 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 9 57 58
        8 1 2 9 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0545 ordered_query3877
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 57 9 58
        84 2 1 2 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0593 ordered_query0661
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 9 57 8
        84 2 11 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3895 ordered_query3827
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 57 9 8
        8 1 19 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3943 ordered_query0611
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0772 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0558_0675 :
    rowColumnCheck integerGrams directData pair0558 675 = true := by
  apply row_decoded_column integerGrams directData pair0558 pair0675
    675 pair_query0675.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0558 pair0675
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0558 pair0675
      8 58 10 60 0
      0 0 0 0
      pair_query0558.permutations pair_query0675.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0558 pair0675
        558 675 92 3 1 3 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0558 pair_query0675
        holo_map092 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 10 60 58
        136 1 2 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0546 ordered_query4078
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 60 10 58
        212 3 1 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0596 ordered_query0728
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 10 60 8
        212 3 10 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3896 ordered_query4028
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 60 10 8
        136 1 29 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3946 ordered_query0678
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1172 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0558_0730 :
    rowColumnCheck integerGrams directData pair0558 730 = true := by
  apply row_decoded_column integerGrams directData pair0558 pair0730
    730 pair_query0730.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0558 pair0730
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0558 pair0730
      8 58 11 59 0
      0 0 0 0
      pair_query0558.permutations pair_query0730.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0558 pair0730
        558 730 92 3 1 4 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0558 pair_query0730
        holo_map092 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 11 59 58
        128 1 2 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0547 ordered_query4011
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 59 11 58
        220 3 1 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0595 ordered_query0795
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 11 59 8
        220 3 9 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3897 ordered_query3961
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 59 11 8
        128 1 39 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3945 ordered_query0745
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1572 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0558_0841 :
    rowColumnCheck integerGrams directData pair0558 841 = true := by
  apply row_decoded_column integerGrams directData pair0558 pair0841
    841 pair_query0841.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0558 pair0841
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0558 pair0841
      8 58 13 61 0
      0 0 0 0
      pair_query0558.permutations pair_query0841.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0558 pair0841
        558 841 92 3 1 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0558 pair_query0841
        holo_map092 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 13 61 58
        12 2 20 16 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0549 ordered_query4145
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0576 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 61 13 58
        80 2 8 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0597 ordered_query0929
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 13 61 8
        80 2 11 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3899 ordered_query4095
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0327 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 61 13 8
        12 2 7 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3947 ordered_query0879
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0221 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0558_1857 :
    rowColumnCheck integerGrams directData pair0558 1857 = true := by
  apply row_decoded_column integerGrams directData pair0558 pair1857
    1857 pair_query1857.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0558 pair1857
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0558 pair1857
      8 58 38 52 0
      0 0 0 0
      pair_query0558.permutations pair_query1857.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0558 pair1857
        558 1857 92 3 1 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0558 pair_query1857
        holo_map092 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 38 52 58
        77 3 1 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0574 ordered_query3542
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 52 38 58
        17 1 5 21 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0588 ordered_query2604
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 38 52 8
        17 1 31 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3924 ordered_query3492
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1255 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 52 38 8
        77 3 16 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3938 ordered_query2554
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0558_1959 :
    rowColumnCheck integerGrams directData pair0558 1959 = true := by
  apply row_decoded_column integerGrams directData pair0558 pair1959
    1959 pair_query1959.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0558 pair1959
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0558 pair1959
      8 58 42 48 0
      0 0 0 0
      pair_query0558.permutations pair_query1959.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0558 pair1959
        558 1959 92 3 1 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0558 pair_query1959
        holo_map092 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 42 48 58
        1 1 5 21 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0578 ordered_query3274
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 48 42 58
        93 3 1 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0584 ordered_query2872
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 42 48 8
        93 3 16 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3928 ordered_query3224
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 48 42 8
        1 1 31 15 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3934 ordered_query2822
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1255 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0559_0193 :
    rowColumnCheck integerGrams directData pair0559 193 = true := by
  apply row_decoded_column integerGrams directData pair0559 pair0193
    193 pair_query0193.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0559 pair0193
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0559 pair0193
      8 59 2 62 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0559.permutations pair_query0193.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0559 pair0193
        559 193 220 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0559 pair_query0193
        holo_map220 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 2 62 59
        204 2 10 16 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0538 ordered_query4213
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 62 2 59
        16 1 5 2 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0598 ordered_query0193
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 2 62 8
        16 1 12 15 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3955 ordered_query4162
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0495 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 62 2 8
        204 2 7 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4015 ordered_query0142
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0197 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0559_0444 :
    rowColumnCheck integerGrams directData pair0559 444 = true := by
  apply row_decoded_column integerGrams directData pair0559 pair0444
    444 pair_query0444.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0559 pair0444
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0559 pair0444
      8 59 6 63 0
      0 0 0 0
      pair_query0559.permutations pair_query0444.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0559 pair0444
        559 444 220 3 1 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0559 pair_query0444
        holo_map220 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 6 63 59
        200 2 20 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0542 ordered_query4280
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0576 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 63 6 59
        20 2 8 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0599 ordered_query0461
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 6 63 8
        20 2 12 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3959 ordered_query4229
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0355 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 63 6 8
        200 2 7 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4016 ordered_query0410
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0221 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0559_0559 :
    rowColumnCheck integerGrams directData pair0559 559 = true := by
  apply row_decoded_column integerGrams directData pair0559 pair0559
    559 pair_query0559.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0559 pair0559
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0559 pair0559
      8 59 8 59 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0559.permutations pair_query0559.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0559 pair0559
        559 559 220 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0559 pair_query0559
        holo_map220 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 8 59 59
        0 0 8 59 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0544 ordered_query4012
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0595 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 59 8 59
        220 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0595 ordered_query0595
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 8 59 8
        220 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query3961 ordered_query3961
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 59 8 8
        0 0 59 8 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query4012 ordered_query0544
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3961 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0559_0618 :
    rowColumnCheck integerGrams directData pair0559 618 = true := by
  apply row_decoded_column integerGrams directData pair0559 pair0618
    618 pair_query0618.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0559 pair0618
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0559 pair0618
      8 59 9 60 0
      0 0 0 0
      pair_query0559.permutations pair_query0618.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0559 pair0618
        559 618 220 3 1 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0559 pair_query0618
        holo_map220 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 9 60 59
        8 1 2 39 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0545 ordered_query4079
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 60 9 59
        212 3 1 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0596 ordered_query0662
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 9 60 8
        212 3 9 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3962 ordered_query4028
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 60 9 8
        8 1 29 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4013 ordered_query0611
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1172 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0559_0672 :
    rowColumnCheck integerGrams directData pair0559 672 = true := by
  apply row_decoded_column integerGrams directData pair0559 pair0672
    672 pair_query0672.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0559 pair0672
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0559 pair0672
      8 59 10 57 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0559.permutations pair_query0672.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0559 pair0672
        559 672 220 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0559 pair_query0672
        holo_map220 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 10 57 59
        136 1 2 9 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0546 ordered_query3878
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 57 10 59
        84 2 1 3 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0593 ordered_query0729
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 10 57 8
        84 2 12 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3963 ordered_query3827
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0346 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 57 10 8
        136 1 19 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4010 ordered_query0678
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0772 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0559_0729 :
    rowColumnCheck integerGrams directData pair0559 729 = true := by
  apply row_decoded_column integerGrams directData pair0559 pair0729
    729 pair_query0729.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0559 pair0729
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0559 pair0729
      8 59 11 58 0
      0 0 0 0
      pair_query0559.permutations pair_query0729.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0559 pair0729
        559 729 220 3 1 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0559 pair_query0729
        holo_map220 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 11 58 59
        128 1 2 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0547 ordered_query3945
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 58 11 59
        92 3 1 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0594 ordered_query0796
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 11 58 8
        92 3 9 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3964 ordered_query3894
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 58 11 8
        128 1 29 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4011 ordered_query0745
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1172 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0559_0894 :
    rowColumnCheck integerGrams directData pair0559 894 = true := by
  apply row_decoded_column integerGrams directData pair0559 pair0894
    894 pair_query0894.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0559 pair0894
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0559 pair0894
      8 59 14 61 0
      0 0 0 0
      pair_query0559.permutations pair_query0894.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0559 pair0894
        559 894 220 3 1 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0559 pair_query0894
        holo_map220 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 14 61 59
        140 2 20 16 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0550 ordered_query4146
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0576 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 61 14 59
        80 2 8 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0597 ordered_query0997
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 14 61 8
        80 2 12 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3967 ordered_query4095
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0355 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 61 14 8
        140 2 7 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4014 ordered_query0946
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0221 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0559_1885 :
    rowColumnCheck integerGrams directData pair0559 1885 = true := by
  apply row_decoded_column integerGrams directData pair0559 pair1885
    1885 pair_query1885.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0559 pair1885
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0559 pair1885
      8 59 39 52 0
      0 0 0 0
      pair_query0559.permutations pair_query1885.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0559 pair1885
        559 1885 220 3 1 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0559 pair_query1885
        holo_map220 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 39 52 59
        205 3 1 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0575 ordered_query3543
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 52 39 59
        17 1 5 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0588 ordered_query2672
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0222 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 39 52 8
        17 1 32 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3992 ordered_query3492
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1295 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 52 39 8
        205 3 16 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4005 ordered_query2621
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0559_1960 :
    rowColumnCheck integerGrams directData pair0559 1960 = true := by
  apply row_decoded_column integerGrams directData pair0559 pair1960
    1960 pair_query1960.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0559 pair1960
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0559 pair1960
      8 59 42 49 0
      0 0 0 0
      pair_query0559.permutations pair_query1960.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0559 pair1960
        559 1960 220 3 1 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0559 pair_query1960
        holo_map220 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 42 49 59
        1 1 5 22 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0578 ordered_query3342
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0222 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 49 42 59
        221 3 1 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0585 ordered_query2873
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 42 49 8
        221 3 16 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3995 ordered_query3291
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 49 42 8
        1 1 32 15 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4002 ordered_query2822
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1295 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0560_0257 :
    rowColumnCheck integerGrams directData pair0560 257 = true := by
  apply row_decoded_column integerGrams directData pair0560 pair0257
    257 pair_query0257.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0560 pair0257
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0560 pair0257
      8 60 3 62 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0560.permutations pair_query0257.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0560 pair0257
        560 257 212 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0560 pair_query0257
        holo_map212 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 3 62 60
        196 2 10 16 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0539 ordered_query4214
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 62 3 60
        16 1 5 3 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0598 ordered_query0261
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 3 62 8
        16 1 13 15 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4023 ordered_query4162
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0535 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 62 3 8
        196 2 7 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4082 ordered_query0209
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0197 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0560_0504 :
    rowColumnCheck integerGrams directData pair0560 504 = true := by
  apply row_decoded_column integerGrams directData pair0560 pair0504
    504 pair_query0504.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0560 pair0504
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0560 pair0504
      8 60 7 63 0
      0 0 0 0
      pair_query0560.permutations pair_query0504.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0560 pair0504
        560 504 212 3 1 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0560 pair_query0504
        holo_map212 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 7 63 60
        192 2 20 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0543 ordered_query4281
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0576 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 63 7 60
        20 2 8 4 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0599 ordered_query0529
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 7 63 8
        20 2 13 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4027 ordered_query4229
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0383 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 63 7 8
        192 2 7 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4083 ordered_query0477
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0221 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0560_0560 :
    rowColumnCheck integerGrams directData pair0560 560 = true := by
  apply row_decoded_column integerGrams directData pair0560 pair0560
    560 pair_query0560.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0560 pair0560
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0560 pair0560
      8 60 8 60 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0560.permutations pair_query0560.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0560 pair0560
        560 560 212 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0560 pair_query0560
        holo_map212 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 8 60 60
        0 0 8 60 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0544 ordered_query4080
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0596 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 60 8 60
        212 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0596 ordered_query0596
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 8 60 8
        212 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query4028 ordered_query4028
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 60 8 8
        0 0 60 8 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query4080 ordered_query0544
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4028 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0560_0617 :
    rowColumnCheck integerGrams directData pair0560 617 = true := by
  apply row_decoded_column integerGrams directData pair0560 pair0617
    617 pair_query0617.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0560 pair0617
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0560 pair0617
      8 60 9 59 0
      0 0 0 0
      pair_query0560.permutations pair_query0617.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0560 pair0617
        560 617 212 3 1 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0560 pair_query0617
        holo_map212 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 9 59 60
        8 1 2 29 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0545 ordered_query4013
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 59 9 60
        220 3 1 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0595 ordered_query0663
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 9 59 8
        220 3 10 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4029 ordered_query3961
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 59 9 8
        8 1 39 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4079 ordered_query0611
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1572 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0560_0673 :
    rowColumnCheck integerGrams directData pair0560 673 = true := by
  apply row_decoded_column integerGrams directData pair0560 pair0673
    673 pair_query0673.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0560 pair0673
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0560 pair0673
      8 60 10 58 0
      0 0 0 0
      pair_query0560.permutations pair_query0673.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0560 pair0673
        560 673 212 3 1 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0560 pair_query0673
        holo_map212 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 10 58 60
        136 1 2 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0546 ordered_query3946
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 58 10 60
        92 3 1 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0594 ordered_query0730
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 10 58 8
        92 3 10 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4030 ordered_query3894
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 58 10 8
        136 1 39 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4078 ordered_query0678
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1572 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0560_0728 :
    rowColumnCheck integerGrams directData pair0560 728 = true := by
  apply row_decoded_column integerGrams directData pair0560 pair0728
    728 pair_query0728.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0560 pair0728
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0560 pair0728
      8 60 11 57 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0560.permutations pair_query0728.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0560 pair0728
        560 728 212 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0560 pair_query0728
        holo_map212 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 11 57 60
        128 1 2 9 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0547 ordered_query3879
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 57 11 60
        84 2 1 4 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0593 ordered_query0797
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 11 57 8
        84 2 13 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4031 ordered_query3827
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0374 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 57 11 8
        128 1 19 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4077 ordered_query0745
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0772 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0560_0946 :
    rowColumnCheck integerGrams directData pair0560 946 = true := by
  apply row_decoded_column integerGrams directData pair0560 pair0946
    946 pair_query0946.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0560 pair0946
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0560 pair0946
      8 60 15 61 0
      0 0 0 0
      pair_query0560.permutations pair_query0946.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0560 pair0946
        560 946 212 3 1 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0560 pair_query0946
        holo_map212 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 15 61 60
        132 2 20 16 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0551 ordered_query4147
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0576 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 61 15 60
        80 2 8 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0597 ordered_query1065
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 15 61 8
        80 2 13 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4035 ordered_query4095
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0383 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 61 15 8
        132 2 7 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4081 ordered_query1013
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0221 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0560_1912 :
    rowColumnCheck integerGrams directData pair0560 1912 = true := by
  apply row_decoded_column integerGrams directData pair0560 pair1912
    1912 pair_query1912.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0560 pair1912
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0560 pair1912
      8 60 40 52 0
      0 0 0 0
      pair_query0560.permutations pair_query1912.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0560 pair1912
        560 1912 212 3 1 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0560 pair_query1912
        holo_map212 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 40 52 60
        197 3 1 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0576 ordered_query3544
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 52 40 60
        17 1 5 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0588 ordered_query2740
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0223 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 40 52 8
        17 1 33 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4060 ordered_query3492
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1335 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 52 40 8
        197 3 16 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4072 ordered_query2688
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0560_1961 :
    rowColumnCheck integerGrams directData pair0560 1961 = true := by
  apply row_decoded_column integerGrams directData pair0560 pair1961
    1961 pair_query1961.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0560 pair1961
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0560 pair1961
      8 60 42 50 0
      0 0 0 0
      pair_query0560.permutations pair_query1961.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0560 pair1961
        560 1961 212 3 1 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0560 pair_query1961
        holo_map212 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 42 50 60
        1 1 5 23 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0578 ordered_query3410
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0223 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 50 42 60
        213 3 1 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0586 ordered_query2874
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 42 50 8
        213 3 16 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4062 ordered_query3358
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 50 42 8
        1 1 33 15 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4070 ordered_query2822
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1335 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0561_0063 :
    rowColumnCheck integerGrams directData pair0561 63 = true := by
  apply row_decoded_column integerGrams directData pair0561 pair0063
    63 pair_query0063.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0561 pair0063
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0561 pair0063
      8 61 0 63 0
      0 0 0 0
      pair_query0561.permutations pair_query0063.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0561 pair0063
        561 63 80 2 8 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0561 pair_query0063
        holo_map080 holo_dim2 holo_nums2
        entry_holo2_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 0 63 61
        68 1 10 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0536 ordered_query4282
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0439 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 63 0 61
        20 2 8 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0599 ordered_query0061
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 0 63 8
        20 2 17 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4087 ordered_query4229
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0495 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 63 0 8
        68 1 29 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4150 ordered_query0008
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1160 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0561_0320 :
    rowColumnCheck integerGrams directData pair0561 320 = true := by
  apply row_decoded_column integerGrams directData pair0561 pair0320
    320 pair_query0320.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0561 pair0320
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0561 pair0320
      8 61 4 62 (-184442809528552495319483134050)
      (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325)
      pair_query0561.permutations pair_query0320.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0561 pair0320
        561 320 80 2 8 9 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0561 pair_query0320
        holo_map080 holo_dim2 holo_nums2
        entry_holo2_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 4 62 61
        64 1 20 29 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0540 ordered_query4215
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0829 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 62 4 61
        16 1 5 4 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0598 ordered_query0329
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 4 62 8
        16 1 14 15 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query4091 ordered_query4162
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0575 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 62 4 8
        64 1 39 30 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query4149 ordered_query0276
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1590 (by decide +kernel))
  · exact scalar030_02

theorem coefficient_0561_0561 :
    rowColumnCheck integerGrams directData pair0561 561 = true := by
  apply row_decoded_column integerGrams directData pair0561 pair0561
    561 pair_query0561.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0561 pair0561
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0561 pair0561
      8 61 8 61 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0561.permutations pair_query0561.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0561 pair0561
        561 561 80 2 8 8 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0561 pair_query0561
        holo_map080 holo_dim2 holo_nums2
        entry_holo2_0120 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 8 61 61
        0 0 8 61 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0544 ordered_query4148
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0597 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 61 8 61
        80 2 8 8 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0597 ordered_query0597
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 8 61 8
        80 2 19 19 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query4095 ordered_query4095
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0551 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 61 8 8
        0 0 61 8 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query4148 ordered_query0544
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4095 (by decide +kernel))
  · exact scalar047_03

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0561_0783 :
    rowColumnCheck integerGrams directData pair0561 783 = true := by
  apply row_decoded_column integerGrams directData pair0561 pair0783
    783 pair_query0783.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0561 pair0783
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0561 pair0783
      8 61 12 57 0
      0 0 0 0
      pair_query0561.permutations pair_query0783.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0561 pair0783
        561 783 80 2 8 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0561 pair_query0783
        holo_map080 holo_dim2 holo_nums2
        entry_holo2_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 12 57 61
        4 1 20 9 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0548 ordered_query3880
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0809 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 57 12 61
        84 2 1 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0593 ordered_query0865
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 12 57 8
        84 2 18 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4099 ordered_query3827
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0514 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 57 12 8
        4 1 19 30 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4144 ordered_query0812
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0790 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0561_0838 :
    rowColumnCheck integerGrams directData pair0561 838 = true := by
  apply row_decoded_column integerGrams directData pair0561 pair0838
    838 pair_query0838.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0561 pair0838
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0561 pair0838
      8 61 13 58 0
      0 0 0 0
      pair_query0561.permutations pair_query0838.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0561 pair0838
        561 838 80 2 8 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0561 pair_query0838
        holo_map080 holo_dim2 holo_nums2
        entry_holo2_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 13 58 61
        12 2 20 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0549 ordered_query3947
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0567 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 58 13 61
        92 3 1 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0594 ordered_query0932
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 13 58 8
        92 3 12 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4100 ordered_query3894
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 58 13 8
        12 2 16 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4145 ordered_query0879
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0473 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0561_0892 :
    rowColumnCheck integerGrams directData pair0561 892 = true := by
  apply row_decoded_column integerGrams directData pair0561 pair0892
    892 pair_query0892.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0561 pair0892
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0561 pair0892
      8 61 14 59 0
      0 0 0 0
      pair_query0561.permutations pair_query0892.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0561 pair0892
        561 892 80 2 8 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0561 pair_query0892
        holo_map080 holo_dim2 holo_nums2
        entry_holo2_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 14 59 61
        140 2 20 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0550 ordered_query4014
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0567 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 59 14 61
        220 3 1 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0595 ordered_query0999
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 14 59 8
        220 3 12 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4101 ordered_query3961
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 59 14 8
        140 2 16 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4146 ordered_query0946
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0473 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0561_0945 :
    rowColumnCheck integerGrams directData pair0561 945 = true := by
  apply row_decoded_column integerGrams directData pair0561 pair0945
    945 pair_query0945.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0561 pair0945
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0561 pair0945
      8 61 15 60 0
      0 0 0 0
      pair_query0561.permutations pair_query0945.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0561 pair0945
        561 945 80 2 8 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0561 pair_query0945
        holo_map080 holo_dim2 holo_nums2
        entry_holo2_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 15 60 61
        132 2 20 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0551 ordered_query4081
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0567 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 60 15 61
        212 3 1 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0596 ordered_query1066
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 15 60 8
        212 3 12 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4102 ordered_query4028
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 60 15 8
        132 2 16 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4147 ordered_query1013
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0473 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0561_1285 :
    rowColumnCheck integerGrams directData pair0561 1285 = true := by
  apply row_decoded_column integerGrams directData pair0561 pair1285
    1285 pair_query1285.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0561 pair1285
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0561 pair1285
      8 61 22 64 0
      0 0 0 0
      pair_query0561.permutations pair_query1285.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0561 pair1285
        561 1285 80 2 8 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0561 pair_query1285
        holo_map080 holo_dim2 holo_nums2
        entry_holo2_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 22 64 61
        6 2 8 16 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0558 ordered_query4349
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 64 22 61
        86 3 0 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0600 ordered_query1535
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 22 64 8
        86 3 9 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4109 ordered_query4296
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 64 22 8
        6 2 7 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4151 ordered_query1482
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0215 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0561_1573 :
    rowColumnCheck integerGrams directData pair0561 1573 = true := by
  apply row_decoded_column integerGrams directData pair0561 pair1573
    1573 pair_query1573.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0561 pair1573
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0561 pair1573
      8 61 29 65 0
      0 0 0 0
      pair_query0561.permutations pair_query1573.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0561 pair1573
        561 1573 80 2 8 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0561 pair_query1573
        holo_map080 holo_dim2 holo_nums2
        entry_holo2_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 29 65 61
        38 2 8 16 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0565 ordered_query4416
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 65 29 61
        118 3 0 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0601 ordered_query2004
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 29 65 8
        118 3 9 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4116 ordered_query4363
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 65 29 8
        38 2 7 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4152 ordered_query1951
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0215 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0561_1812 :
    rowColumnCheck integerGrams directData pair0561 1812 = true := by
  apply row_decoded_column integerGrams directData pair0561 pair1812
    1812 pair_query1812.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0561 pair1812
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0561 pair1812
      8 61 36 66 0
      0 0 0 0
      pair_query0561.permutations pair_query1812.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0561 pair1812
        561 1812 80 2 8 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0561 pair_query1812
        holo_map080 holo_dim2 holo_nums2
        entry_holo2_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 36 66 61
        36 2 8 16 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0572 ordered_query4483
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 66 36 61
        116 3 0 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0602 ordered_query2473
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 36 66 8
        116 3 9 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4123 ordered_query4430
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 66 36 8
        36 2 7 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4153 ordered_query2420
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0215 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0561_1829 :
    rowColumnCheck integerGrams directData pair0561 1829 = true := by
  apply row_decoded_column integerGrams directData pair0561 pair1829
    1829 pair_query1829.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0561 pair1829
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0561 pair1829
      8 61 37 53 181455657647865285794310501300
      (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730)
      pair_query0561.permutations pair_query1829.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0561 pair1829
        561 1829 80 2 8 11 14
        (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0561 pair_query1829
        holo_map080 holo_dim2 holo_nums2
        entry_holo2_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 37 53 61
        69 2 1 23 28
        1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0573 ordered_query3612
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 53 37 61
        21 2 8 20 28
        1 (-1) 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query0589 ordered_query2540
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 37 53 8
        21 2 25 19 28
        (-1) 1 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query4124 ordered_query3559
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0719 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 53 37 8
        69 2 26 10 28
        (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query4140 ordered_query2487
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0738 (by decide +kernel))
  · exact scalar047_00

theorem coefficient_0561_1938 :
    rowColumnCheck integerGrams directData pair0561 1938 = true := by
  apply row_decoded_column integerGrams directData pair0561 pair1938
    1938 pair_query1938.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0561 pair1938
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0561 pair1938
      8 61 41 52 0
      0 0 0 0
      pair_query0561.permutations pair_query1938.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0561 pair1938
        561 1938 80 2 8 12 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0561 pair_query1938
        holo_map080 holo_dim2 holo_nums2
        entry_holo2_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 41 52 61
        65 2 8 22 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0577 ordered_query3545
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 52 41 61
        17 1 5 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0588 ordered_query2808
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 41 52 8
        17 1 34 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4128 ordered_query3492
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1375 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 52 41 8
        65 2 27 19 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4139 ordered_query2755
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0775 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0561_1962 :
    rowColumnCheck integerGrams directData pair0561 1962 = true := by
  apply row_decoded_column integerGrams directData pair0561 pair1962
    1962 pair_query1962.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0561 pair1962
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0561 pair1962
      8 61 42 51 0
      0 0 0 0
      pair_query0561.permutations pair_query1962.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0561 pair1962
        561 1962 80 2 8 13 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0561 pair_query1962
        holo_map080 holo_dim2 holo_nums2
        entry_holo2_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 42 51 61
        1 1 5 24 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0578 ordered_query3478
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 51 42 61
        81 2 8 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0587 ordered_query2875
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 42 51 8
        81 2 27 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4129 ordered_query3425
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0775 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 51 42 8
        1 1 34 15 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4138 ordered_query2822
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1375 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0561_1982 :
    rowColumnCheck integerGrams directData pair0561 1982 = true := by
  apply row_decoded_column integerGrams directData pair0561 pair1982
    1982 pair_query1982.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0561 pair1982
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0561 pair1982
      8 61 43 47 (-181455657647865285794310501300)
      34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675
      pair_query0561.permutations pair_query1982.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0561 pair1982
        561 1982 80 2 8 10 14
        (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0561 pair_query1982
        holo_map080 holo_dim2 holo_nums2
        entry_holo2_0122 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 43 47 61
        5 2 8 20 28
        1 1 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query0579 ordered_query3210
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 47 43 61
        85 2 1 23 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0583 ordered_query2942
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 43 47 8
        85 2 26 10 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query4130 ordered_query3157
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0738 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 47 43 8
        5 2 25 19 28
        1 1 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query4134 ordered_query2889
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0719 (by decide +kernel))
  · exact scalar030_01

theorem coefficient_0562_0057 :
    rowColumnCheck integerGrams directData pair0562 57 = true := by
  apply row_decoded_column integerGrams directData pair0562 pair0057
    57 pair_query0057.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0562 pair0057
    23865452385123749400000000000 0 4
    ((-4375064988034342296894599400) + ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0562 pair0057
      8 62 0 57 (-4375064988034342296894599400)
      (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670)
      pair_query0562.permutations pair_query0057.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0562 pair0057
        562 57 16 1 5 0 20
        1 1 (-4375064988034342296894599400) (-4375064988034342296894599400)
        _ _ IntegerQuarticData.holo1 pair_query0562 pair_query0057
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 0 57 62
        68 1 10 9 40
        1 1 (-35964312992178502628690843850) (-35964312992178502628690843850) IntegerQuarticData.mixed1
        ordered_query0536 ordered_query3881
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0409 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 57 0 62
        84 2 1 0 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query0593 ordered_query0062
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 0 57 8
        84 2 17 10 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query4154 ordered_query3827
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0486 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 57 0 8
        68 1 19 0 40
        1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1
        ordered_query4211 ordered_query0008
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0760 (by decide +kernel))
  · exact scalar057_05

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0562_0124 :
    rowColumnCheck integerGrams directData pair0562 124 = true := by
  apply row_decoded_column integerGrams directData pair0562 pair0124
    124 pair_query0124.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0562 pair0124
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0562 pair0124
      8 62 1 58 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0562.permutations pair_query0124.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0562 pair0124
        562 124 16 1 5 1 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0562 pair_query0124
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0101 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 1 58 62
        76 2 10 7 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0537 ordered_query3948
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 58 1 62
        92 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0594 ordered_query0129
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 1 58 8
        92 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query4155 ordered_query3894
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 58 1 8
        76 2 16 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query4212 ordered_query0075
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0449 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0562_0190 :
    rowColumnCheck integerGrams directData pair0562 190 = true := by
  apply row_decoded_column integerGrams directData pair0562 pair0190
    190 pair_query0190.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0562 pair0190
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0562 pair0190
      8 62 2 59 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0562.permutations pair_query0190.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0562 pair0190
        562 190 16 1 5 2 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0562 pair_query0190
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 2 59 62
        204 2 10 7 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0538 ordered_query4015
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 59 2 62
        220 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0595 ordered_query0196
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 2 59 8
        220 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query4156 ordered_query3961
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 59 2 8
        204 2 16 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query4213 ordered_query0142
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0449 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0562_0255 :
    rowColumnCheck integerGrams directData pair0562 255 = true := by
  apply row_decoded_column integerGrams directData pair0562 pair0255
    255 pair_query0255.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0562 pair0255
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0562 pair0255
      8 62 3 60 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0562.permutations pair_query0255.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0562 pair0255
        562 255 16 1 5 3 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0562 pair_query0255
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0103 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 3 60 62
        196 2 10 7 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0539 ordered_query4082
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 60 3 62
        212 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0596 ordered_query0263
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 3 60 8
        212 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query4157 ordered_query4028
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 60 3 8
        196 2 16 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query4214 ordered_query0209
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0449 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0562_0319 :
    rowColumnCheck integerGrams directData pair0562 319 = true := by
  apply row_decoded_column integerGrams directData pair0562 pair0319
    319 pair_query0319.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0562 pair0319
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0562 pair0319
      8 62 4 61 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0562.permutations pair_query0319.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0562 pair0319
        562 319 16 1 5 4 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0562 pair_query0319
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 4 61 62
        64 1 20 39 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0540 ordered_query4149
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0839 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 61 4 62
        80 2 8 9 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query0597 ordered_query0330
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 4 61 8
        80 2 18 19 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query4158 ordered_query4095
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0523 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 61 4 8
        64 1 29 30 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query4215 ordered_query0276
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1190 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0562_0562 :
    rowColumnCheck integerGrams directData pair0562 562 = true := by
  apply row_decoded_column integerGrams directData pair0562 pair0562
    562 pair_query0562.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0562 pair0562
    23865452385123749400000000000 16 4
    (216693743492077617554804555540 + ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0562 pair0562
      8 62 8 62 216693743492077617554804555540
      (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520)
      pair_query0562.permutations pair_query0562.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0562 pair0562
        562 562 16 1 5 5 20
        1 1 216693743492077617554804555540 216693743492077617554804555540
        _ _ IntegerQuarticData.holo1 pair_query0562 pair_query0562
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 8 62 62
        0 0 8 62 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query0544 ordered_query4216
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0598 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 62 8 62
        16 1 5 5 40
        1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1
        ordered_query0598 ordered_query0598
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0205 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 8 62 8
        16 1 15 15 40
        1 1 61196694236783576917137692000 61196694236783576917137692000 IntegerQuarticData.mixed1
        ordered_query4162 ordered_query4162
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0615 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 62 8 8
        0 0 62 8 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query4216 ordered_query0544
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4162 (by decide +kernel))
  · exact scalar057_06

theorem coefficient_0562_0789 :
    rowColumnCheck integerGrams directData pair0562 789 = true := by
  apply row_decoded_column integerGrams directData pair0562 pair0789
    789 pair_query0789.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0562 pair0789
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0562 pair0789
      8 62 12 63 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0562.permutations pair_query0789.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0562 pair0789
        562 789 16 1 5 6 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0562 pair_query0789
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0106 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 12 63 62
        4 1 20 39 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0548 ordered_query4283
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0839 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 63 12 62
        20 2 8 9 28
        1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query0599 ordered_query0866
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 12 63 8
        20 2 18 19 28
        1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query4166 ordered_query4229
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0523 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 63 12 8
        4 1 29 30 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query4217 ordered_query0812
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1190 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0562_1000 :
    rowColumnCheck integerGrams directData pair0562 1000 = true := by
  apply row_decoded_column integerGrams directData pair0562 pair1000
    1000 pair_query1000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0562 pair1000
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0562 pair1000
      8 62 16 64 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0562.permutations pair_query1000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0562 pair1000
        562 1000 16 1 5 7 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0562 pair_query1000
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 16 64 62
        70 2 1 16 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0552 ordered_query4350
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 64 16 62
        86 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0600 ordered_query1134
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 16 64 8
        86 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query4170 ordered_query4296
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 64 16 8
        70 2 7 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query4218 ordered_query1080
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0206 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0562_1330 :
    rowColumnCheck integerGrams directData pair0562 1330 = true := by
  apply row_decoded_column integerGrams directData pair0562 pair1330
    1330 pair_query1330.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0562 pair1330
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0562 pair1330
      8 62 23 65 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0562.permutations pair_query1330.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0562 pair1330
        562 1330 16 1 5 8 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0562 pair_query1330
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0108 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 23 65 62
        102 2 1 16 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0559 ordered_query4417
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 65 23 62
        118 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0601 ordered_query1603
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 23 65 8
        118 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query4177 ordered_query4363
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 65 23 8
        102 2 7 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query4219 ordered_query1549
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0206 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0562_1611 :
    rowColumnCheck integerGrams directData pair0562 1611 = true := by
  apply row_decoded_column integerGrams directData pair0562 pair1611
    1611 pair_query1611.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0562 pair1611
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0562 pair1611
      8 62 30 66 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0562.permutations pair_query1611.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0562 pair1611
        562 1611 16 1 5 9 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0562 pair_query1611
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 30 66 62
        100 2 1 16 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0566 ordered_query4484
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 66 30 62
        116 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0602 ordered_query2072
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 30 66 8
        116 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query4184 ordered_query4430
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 66 30 8
        100 2 7 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query4220 ordered_query2018
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0206 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0562_1823 :
    rowColumnCheck integerGrams directData pair0562 1823 = true := by
  apply row_decoded_column integerGrams directData pair0562 pair1823
    1823 pair_query1823.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0562 pair1823
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0562 pair1823
      8 62 37 47 0
      0 0 0 0
      pair_query0562.permutations pair_query1823.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0562 pair1823
        562 1823 16 1 5 10 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0562 pair_query1823
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 37 47 62
        69 2 1 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0573 ordered_query3211
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 47 37 62
        85 2 1 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0583 ordered_query2541
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 37 47 8
        85 2 25 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4191 ordered_query3157
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0710 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 47 37 8
        69 2 25 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4201 ordered_query2487
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0710 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0562_1853 :
    rowColumnCheck integerGrams directData pair0562 1853 = true := by
  apply row_decoded_column integerGrams directData pair0562 pair1853
    1853 pair_query1853.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0562 pair1853
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0562 pair1853
      8 62 38 48 0
      0 0 0 0
      pair_query0562.permutations pair_query1853.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0562 pair1853
        562 1853 16 1 5 11 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0562 pair_query1853
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0111 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 38 48 62
        77 3 1 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0574 ordered_query3278
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 48 38 62
        93 3 1 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0584 ordered_query2608
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 38 48 8
        93 3 17 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4192 ordered_query3224
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 48 38 8
        77 3 17 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4202 ordered_query2554
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0562_1882 :
    rowColumnCheck integerGrams directData pair0562 1882 = true := by
  apply row_decoded_column integerGrams directData pair0562 pair1882
    1882 pair_query1882.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0562 pair1882
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0562 pair1882
      8 62 39 49 0
      0 0 0 0
      pair_query0562.permutations pair_query1882.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0562 pair1882
        562 1882 16 1 5 12 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0562 pair_query1882
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 39 49 62
        205 3 1 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0575 ordered_query3345
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 49 39 62
        221 3 1 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0585 ordered_query2675
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 39 49 8
        221 3 17 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4193 ordered_query3291
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 49 39 8
        205 3 17 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4203 ordered_query2621
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0562_1910 :
    rowColumnCheck integerGrams directData pair0562 1910 = true := by
  apply row_decoded_column integerGrams directData pair0562 pair1910
    1910 pair_query1910.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0562 pair1910
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0562 pair1910
      8 62 40 50 0
      0 0 0 0
      pair_query0562.permutations pair_query1910.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0562 pair1910
        562 1910 16 1 5 13 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0562 pair_query1910
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 40 50 62
        197 3 1 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0576 ordered_query3412
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 50 40 62
        213 3 1 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0586 ordered_query2742
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 40 50 8
        213 3 17 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4194 ordered_query3358
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 50 40 8
        197 3 17 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4204 ordered_query2688
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0562_1937 :
    rowColumnCheck integerGrams directData pair0562 1937 = true := by
  apply row_decoded_column integerGrams directData pair0562 pair1937
    1937 pair_query1937.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0562 pair1937
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0562 pair1937
      8 62 41 51 0
      0 0 0 0
      pair_query0562.permutations pair_query1937.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0562 pair1937
        562 1937 16 1 5 14 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0562 pair_query1937
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 41 51 62
        65 2 8 23 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0577 ordered_query3479
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 51 41 62
        81 2 8 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0587 ordered_query2809
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 41 51 8
        81 2 26 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4195 ordered_query3425
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0747 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 51 41 8
        65 2 26 19 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4205 ordered_query2755
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0747 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0562_1963 :
    rowColumnCheck integerGrams directData pair0562 1963 = true := by
  apply row_decoded_column integerGrams directData pair0562 pair1963
    1963 pair_query1963.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0562 pair1963
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0562 pair1963
      8 62 42 52 0
      0 0 0 0
      pair_query0562.permutations pair_query1963.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0562 pair1963
        562 1963 16 1 5 15 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0562 pair_query1963
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 42 52 62
        1 1 5 25 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0578 ordered_query3546
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 52 42 62
        17 1 5 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0588 ordered_query2876
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 42 52 8
        17 1 35 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4196 ordered_query3492
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1415 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 52 42 8
        1 1 35 15 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4206 ordered_query2822
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1415 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0562_1988 :
    rowColumnCheck integerGrams directData pair0562 1988 = true := by
  apply row_decoded_column integerGrams directData pair0562 pair1988
    1988 pair_query1988.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0562 pair1988
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0562 pair1988
      8 62 43 53 0
      0 0 0 0
      pair_query0562.permutations pair_query1988.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0562 pair1988
        562 1988 16 1 5 16 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0562 pair_query1988
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 43 53 62
        5 2 8 23 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0579 ordered_query3613
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 53 43 62
        21 2 8 23 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0589 ordered_query2943
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 43 53 8
        21 2 26 19 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4197 ordered_query3559
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0747 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 53 43 8
        5 2 26 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4207 ordered_query2889
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0747 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0562_2012 :
    rowColumnCheck integerGrams directData pair0562 2012 = true := by
  apply row_decoded_column integerGrams directData pair0562 pair2012
    2012 pair_query2012.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0562 pair2012
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0562 pair2012
      8 62 44 54 0
      0 0 0 0
      pair_query0562.permutations pair_query2012.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0562 pair2012
        562 2012 16 1 5 17 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0562 pair_query2012
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 44 54 62
        71 3 0 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0580 ordered_query3680
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 54 44 62
        87 3 0 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0590 ordered_query3010
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 44 54 8
        87 3 16 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4198 ordered_query3626
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 54 44 8
        71 3 16 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4208 ordered_query2956
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0562_2035 :
    rowColumnCheck integerGrams directData pair0562 2035 = true := by
  apply row_decoded_column integerGrams directData pair0562 pair2035
    2035 pair_query2035.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0562 pair2035
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0562 pair2035
      8 62 45 55 0
      0 0 0 0
      pair_query0562.permutations pair_query2035.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0562 pair2035
        562 2035 16 1 5 18 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0562 pair_query2035
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 45 55 62
        103 3 0 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0581 ordered_query3747
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 55 45 62
        119 3 0 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0591 ordered_query3077
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 45 55 8
        119 3 16 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4199 ordered_query3693
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 55 45 8
        103 3 16 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4209 ordered_query3023
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0562_2057 :
    rowColumnCheck integerGrams directData pair0562 2057 = true := by
  apply row_decoded_column integerGrams directData pair0562 pair2057
    2057 pair_query2057.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0562 pair2057
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0562 pair2057
      8 62 46 56 0
      0 0 0 0
      pair_query0562.permutations pair_query2057.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0562 pair2057
        562 2057 16 1 5 19 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0562 pair_query2057
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 46 56 62
        101 3 0 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0582 ordered_query3814
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 56 46 62
        117 3 0 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0592 ordered_query3144
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 46 56 8
        117 3 16 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4200 ordered_query3760
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 56 46 8
        101 3 16 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4210 ordered_query3090
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0563_0061 :
    rowColumnCheck integerGrams directData pair0563 61 = true := by
  apply row_decoded_column integerGrams directData pair0563 pair0061
    61 pair_query0061.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0563 pair0061
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0563 pair0061
      8 63 0 61 0
      0 0 0 0
      pair_query0563.permutations pair_query0061.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0563 pair0061
        563 61 20 2 8 0 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0563 pair_query0061
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 0 61 63
        68 1 10 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0536 ordered_query4150
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0429 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 61 0 63
        80 2 8 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0597 ordered_query0063
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 0 61 8
        80 2 17 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4221 ordered_query4095
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0495 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 61 0 8
        68 1 39 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4282 ordered_query0008
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1560 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0563_0315 :
    rowColumnCheck integerGrams directData pair0563 315 = true := by
  apply row_decoded_column integerGrams directData pair0563 pair0315
    315 pair_query0315.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0563 pair0315
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0563 pair0315
      8 63 4 57 0
      0 0 0 0
      pair_query0563.permutations pair_query0315.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0563 pair0315
        563 315 20 2 8 1 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0563 pair_query0315
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 4 57 63
        64 1 20 9 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0540 ordered_query3882
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0809 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 57 4 63
        84 2 1 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0593 ordered_query0331
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 4 57 8
        84 2 19 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4225 ordered_query3827
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0542 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 57 4 8
        64 1 19 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4278 ordered_query0276
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0790 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0563_0378 :
    rowColumnCheck integerGrams directData pair0563 378 = true := by
  apply row_decoded_column integerGrams directData pair0563 pair0378
    378 pair_query0378.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0563 pair0378
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0563 pair0378
      8 63 5 58 0
      0 0 0 0
      pair_query0563.permutations pair_query0378.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0563 pair0378
        563 378 20 2 8 2 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0563 pair_query0378
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 5 58 63
        72 2 20 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0541 ordered_query3949
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0567 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 58 5 63
        92 3 1 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0594 ordered_query0398
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 5 58 8
        92 3 13 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4226 ordered_query3894
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 58 5 8
        72 2 16 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4279 ordered_query0343
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0473 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0563_0440 :
    rowColumnCheck integerGrams directData pair0563 440 = true := by
  apply row_decoded_column integerGrams directData pair0563 pair0440
    440 pair_query0440.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0563 pair0440
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0563 pair0440
      8 63 6 59 0
      0 0 0 0
      pair_query0563.permutations pair_query0440.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0563 pair0440
        563 440 20 2 8 3 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0563 pair_query0440
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 6 59 63
        200 2 20 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0542 ordered_query4016
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0567 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 59 6 63
        220 3 1 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0595 ordered_query0465
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 6 59 8
        220 3 13 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4227 ordered_query3961
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 59 6 8
        200 2 16 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4280 ordered_query0410
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0473 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0563_0501 :
    rowColumnCheck integerGrams directData pair0563 501 = true := by
  apply row_decoded_column integerGrams directData pair0563 pair0501
    501 pair_query0501.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0563 pair0501
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0563 pair0501
      8 63 7 60 0
      0 0 0 0
      pair_query0563.permutations pair_query0501.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0563 pair0501
        563 501 20 2 8 4 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0563 pair_query0501
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 7 60 63
        192 2 20 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0543 ordered_query4083
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0567 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 60 7 63
        212 3 1 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0596 ordered_query0532
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 7 60 8
        212 3 13 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4228 ordered_query4028
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 60 7 8
        192 2 16 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4281 ordered_query0477
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0473 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0563_0563 :
    rowColumnCheck integerGrams directData pair0563 563 = true := by
  apply row_decoded_column integerGrams directData pair0563 pair0563
    563 pair_query0563.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0563 pair0563
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0563 pair0563
      8 63 8 63 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0563.permutations pair_query0563.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0563 pair0563
        563 563 20 2 8 8 14
        1 1 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0563 pair_query0563
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0120 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 8 63 63
        0 0 8 63 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0544 ordered_query4284
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0599 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 63 8 63
        20 2 8 8 28
        1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0599 ordered_query0599
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 8 63 8
        20 2 19 19 28
        1 1 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query4229 ordered_query4229
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0551 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 63 8 8
        0 0 63 8 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query4284 ordered_query0544
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4229 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_0563_0788 :
    rowColumnCheck integerGrams directData pair0563 788 = true := by
  apply row_decoded_column integerGrams directData pair0563 pair0788
    788 pair_query0788.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0563 pair0788
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0563 pair0788
      8 63 12 62 (-184442809528552495319483134050)
      (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325)
      pair_query0563.permutations pair_query0788.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0563 pair0788
        563 788 20 2 8 9 14
        1 1 (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0563 pair_query0788
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 12 62 63
        4 1 20 29 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0548 ordered_query4217
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0829 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 62 12 63
        16 1 5 6 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0598 ordered_query0867
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 12 62 8
        16 1 16 15 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query4233 ordered_query4162
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0655 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 62 12 8
        4 1 39 30 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query4283 ordered_query0812
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1590 (by decide +kernel))
  · exact scalar030_02

theorem coefficient_0563_1194 :
    rowColumnCheck integerGrams directData pair0563 1194 = true := by
  apply row_decoded_column integerGrams directData pair0563 pair1194
    1194 pair_query1194.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0563 pair1194
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0563 pair1194
      8 63 20 64 0
      0 0 0 0
      pair_query0563.permutations pair_query1194.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0563 pair1194
        563 1194 20 2 8 5 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0563 pair_query1194
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 20 64 63
        66 2 8 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0556 ordered_query4351
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 64 20 63
        86 3 0 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0600 ordered_query1403
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 20 64 8
        86 3 10 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4241 ordered_query4296
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 64 20 8
        66 2 7 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4285 ordered_query1348
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0215 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0563_1496 :
    rowColumnCheck integerGrams directData pair0563 1496 = true := by
  apply row_decoded_column integerGrams directData pair0563 pair1496
    1496 pair_query1496.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0563 pair1496
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0563 pair1496
      8 63 27 65 0
      0 0 0 0
      pair_query0563.permutations pair_query1496.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0563 pair1496
        563 1496 20 2 8 6 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0563 pair_query1496
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 27 65 63
        98 2 8 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0563 ordered_query4418
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 65 27 63
        118 3 0 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0601 ordered_query1872
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 27 65 8
        118 3 10 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4248 ordered_query4363
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 65 27 8
        98 2 7 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4286 ordered_query1817
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0215 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0563_1749 :
    rowColumnCheck integerGrams directData pair0563 1749 = true := by
  apply row_decoded_column integerGrams directData pair0563 pair1749
    1749 pair_query1749.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0563 pair1749
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0563 pair1749
      8 63 34 66 0
      0 0 0 0
      pair_query0563.permutations pair_query1749.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0563 pair1749
        563 1749 20 2 8 7 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0563 pair_query1749
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 34 66 63
        96 2 8 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0570 ordered_query4485
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 66 34 63
        116 3 0 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0602 ordered_query2341
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 34 66 8
        116 3 10 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4255 ordered_query4430
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 66 34 8
        96 2 7 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4287 ordered_query2286
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0215 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0563_1827 :
    rowColumnCheck integerGrams directData pair0563 1827 = true := by
  apply row_decoded_column integerGrams directData pair0563 pair1827
    1827 pair_query1827.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0563 pair1827
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0563 pair1827
      8 63 37 51 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query0563.permutations pair_query1827.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0563 pair1827
        563 1827 20 2 8 11 14
        1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0563 pair_query1827
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 37 51 63
        69 2 1 22 28
        1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0573 ordered_query3480
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 51 37 63
        81 2 8 20 28
        (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query0587 ordered_query2542
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 37 51 8
        81 2 25 19 28
        (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query4258 ordered_query3425
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0719 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 51 37 8
        69 2 27 10 28
        (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query4272 ordered_query2487
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0766 (by decide +kernel))
  · exact scalar047_01

theorem coefficient_0563_1933 :
    rowColumnCheck integerGrams directData pair0563 1933 = true := by
  apply row_decoded_column integerGrams directData pair0563 pair1933
    1933 pair_query1933.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0563 pair1933
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0563 pair1933
      8 63 41 47 181455657647865285794310501300
      (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675)
      pair_query0563.permutations pair_query1933.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0563 pair1933
        563 1933 20 2 8 10 14
        1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0563 pair_query1933
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0122 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 41 47 63
        65 2 8 20 28
        (-1) 1 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query0577 ordered_query3212
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 47 41 63
        85 2 1 22 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0583 ordered_query2810
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 41 47 8
        85 2 27 10 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query4262 ordered_query3157
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0766 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 47 41 8
        65 2 25 19 28
        1 (-1) 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query4268 ordered_query2755
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0719 (by decide +kernel))
  · exact scalar030_00

theorem coefficient_0563_1964 :
    rowColumnCheck integerGrams directData pair0563 1964 = true := by
  apply row_decoded_column integerGrams directData pair0563 pair1964
    1964 pair_query1964.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0563 pair1964
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0563 pair1964
      8 63 42 53 0
      0 0 0 0
      pair_query0563.permutations pair_query1964.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0563 pair1964
        563 1964 20 2 8 13 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0563 pair_query1964
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 42 53 63
        1 1 5 26 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0578 ordered_query3614
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 53 42 63
        21 2 8 22 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0589 ordered_query2877
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 42 53 8
        21 2 27 19 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4263 ordered_query3559
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0775 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 53 42 8
        1 1 36 15 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4274 ordered_query2822
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1455 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0563_1987 :
    rowColumnCheck integerGrams directData pair0563 1987 = true := by
  apply row_decoded_column integerGrams directData pair0563 pair1987
    1987 pair_query1987.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0563 pair1987
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0563 pair1987
      8 63 43 52 0
      0 0 0 0
      pair_query0563.permutations pair_query1987.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0563 pair1987
        563 1987 20 2 8 12 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0563 pair_query1987
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 43 52 63
        5 2 8 22 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0579 ordered_query3547
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 52 43 63
        17 1 5 26 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0588 ordered_query2944
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 43 52 8
        17 1 36 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4264 ordered_query3492
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1455 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 52 43 8
        5 2 27 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4273 ordered_query2889
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0775 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0564_0564 :
    rowColumnCheck integerGrams directData pair0564 564 = true := by
  apply row_decoded_column integerGrams directData pair0564 pair0564
    564 pair_query0564.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0564 pair0564
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0564 pair0564
      8 64 8 64 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0564.permutations pair_query0564.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0564 pair0564
        564 564 86 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0564 pair_query0564
        holo_map086 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 8 64 64
        0 0 8 64 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0544 ordered_query4352
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0600 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 64 8 64
        86 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0600 ordered_query0600
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 8 64 8
        86 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query4296 ordered_query4296
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 64 8 8
        0 0 64 8 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query4352 ordered_query0544
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4296 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0564_0998 :
    rowColumnCheck integerGrams directData pair0564 998 = true := by
  apply row_decoded_column integerGrams directData pair0564 pair0998
    998 pair_query0998.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0564 pair0998
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0564 pair0998
      8 64 16 62 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0564.permutations pair_query0998.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0564 pair0998
        564 998 86 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0564 pair_query0998
        holo_map086 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 16 62 64
        70 2 1 7 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0552 ordered_query4218
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 62 16 64
        16 1 5 7 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0598 ordered_query1136
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0207 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 16 62 8
        16 1 17 15 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4304 ordered_query4162
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0695 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 62 16 8
        70 2 16 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4350 ordered_query1080
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0458 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0564_1193 :
    rowColumnCheck integerGrams directData pair0564 1193 = true := by
  apply row_decoded_column integerGrams directData pair0564 pair1193
    1193 pair_query1193.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0564 pair1193
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0564 pair1193
      8 64 20 63 0
      0 0 0 0
      pair_query0564.permutations pair_query1193.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0564 pair1193
        564 1193 86 3 0 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0564 pair_query1193
        holo_map086 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 20 63 64
        66 2 8 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0556 ordered_query4285
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 63 20 64
        20 2 8 5 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0599 ordered_query1404
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 20 63 8
        20 2 14 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4308 ordered_query4229
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0411 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 63 20 8
        66 2 16 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4351 ordered_query1348
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0467 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0564_1233 :
    rowColumnCheck integerGrams directData pair0564 1233 = true := by
  apply row_decoded_column integerGrams directData pair0564 pair1233
    1233 pair_query1233.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0564 pair1233
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0564 pair1233
      8 64 21 57 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0564.permutations pair_query1233.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0564 pair1233
        564 1233 86 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0564 pair_query1233
        holo_map086 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 21 57 64
        2 1 5 9 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0557 ordered_query3883
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 57 21 64
        84 2 1 5 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0593 ordered_query1471
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 21 57 8
        84 2 14 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4309 ordered_query3827
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0402 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 57 21 8
        2 1 19 15 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4345 ordered_query1415
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0775 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0564_1282 :
    rowColumnCheck integerGrams directData pair0564 1282 = true := by
  apply row_decoded_column integerGrams directData pair0564 pair1282
    1282 pair_query1282.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0564 pair1282
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0564 pair1282
      8 64 22 61 0
      0 0 0 0
      pair_query0564.permutations pair_query1282.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0564 pair1282
        564 1282 86 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0564 pair_query1282
        holo_map086 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 22 61 64
        6 2 8 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0558 ordered_query4151
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 61 22 64
        80 2 8 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0597 ordered_query1538
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 22 61 8
        80 2 14 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4310 ordered_query4095
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0411 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 61 22 8
        6 2 16 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4349 ordered_query1482
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0467 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0564_1536 :
    rowColumnCheck integerGrams directData pair0564 1536 = true := by
  apply row_decoded_column integerGrams directData pair0564 pair1536
    1536 pair_query1536.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0564 pair1536
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0564 pair1536
      8 64 28 66 0
      0 0 0 0
      pair_query0564.permutations pair_query1536.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0564 pair1536
        564 1536 86 3 0 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0564 pair_query1536
        holo_map086 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 28 66 64
        34 1 5 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0564 ordered_query4486
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 66 28 64
        116 3 0 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0602 ordered_query1940
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 28 66 8
        116 3 13 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4316 ordered_query4430
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 66 28 8
        34 1 29 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4354 ordered_query1884
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1175 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0564_1780 :
    rowColumnCheck integerGrams directData pair0564 1780 = true := by
  apply row_decoded_column integerGrams directData pair0564 pair1780
    1780 pair_query1780.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0564 pair1780
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0564 pair1780
      8 64 35 65 0
      0 0 0 0
      pair_query0564.permutations pair_query1780.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0564 pair1780
        564 1780 86 3 0 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0564 pair_query1780
        holo_map086 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 35 65 64
        32 1 5 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0571 ordered_query4419
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 65 35 64
        118 3 0 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0601 ordered_query2409
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 35 65 8
        118 3 12 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4323 ordered_query4363
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 65 35 8
        32 1 39 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4353 ordered_query2353
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1575 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0564_1965 :
    rowColumnCheck integerGrams directData pair0564 1965 = true := by
  apply row_decoded_column integerGrams directData pair0564 pair1965
    1965 pair_query1965.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0564 pair1965
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0564 pair1965
      8 64 42 54 0
      0 0 0 0
      pair_query0564.permutations pair_query1965.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0564 pair1965
        564 1965 86 3 0 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0564 pair_query1965
        holo_map086 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 42 54 64
        1 1 5 27 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0578 ordered_query3682
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 54 42 64
        87 3 0 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0590 ordered_query2878
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 42 54 8
        87 3 17 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4330 ordered_query3626
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 54 42 8
        1 1 37 15 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4342 ordered_query2822
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1495 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0564_2010 :
    rowColumnCheck integerGrams directData pair0564 2010 = true := by
  apply row_decoded_column integerGrams directData pair0564 pair2010
    2010 pair_query2010.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0564 pair2010
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0564 pair2010
      8 64 44 52 0
      0 0 0 0
      pair_query0564.permutations pair_query2010.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0564 pair2010
        564 2010 86 3 0 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0564 pair_query2010
        holo_map086 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 44 52 64
        71 3 0 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0580 ordered_query3548
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 52 44 64
        17 1 5 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0588 ordered_query3012
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 44 52 8
        17 1 37 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4332 ordered_query3492
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1495 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 52 44 8
        71 3 17 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4340 ordered_query2956
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0565_0565 :
    rowColumnCheck integerGrams directData pair0565 565 = true := by
  apply row_decoded_column integerGrams directData pair0565 pair0565
    565 pair_query0565.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0565 pair0565
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0565 pair0565
      8 65 8 65 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0565.permutations pair_query0565.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0565 pair0565
        565 565 118 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0565 pair_query0565
        holo_map118 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 8 65 65
        0 0 8 65 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0544 ordered_query4420
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0601 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 65 8 65
        118 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0601 ordered_query0601
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 8 65 8
        118 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query4363 ordered_query4363
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 65 8 8
        0 0 65 8 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query4420 ordered_query0544
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4363 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0565_1242 :
    rowColumnCheck integerGrams directData pair0565 1242 = true := by
  apply row_decoded_column integerGrams directData pair0565 pair1242
    1242 pair_query1242.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0565 pair1242
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0565 pair1242
      8 65 21 66 0
      0 0 0 0
      pair_query0565.permutations pair_query1242.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0565 pair1242
        565 1242 118 3 0 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0565 pair_query1242
        holo_map118 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 21 66 65
        2 1 5 39 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0557 ordered_query4487
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 66 21 65
        116 3 0 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0602 ordered_query1472
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 21 66 8
        116 3 12 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4376 ordered_query4430
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 66 21 8
        2 1 29 15 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4421 ordered_query1415
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1175 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0565_1327 :
    rowColumnCheck integerGrams directData pair0565 1327 = true := by
  apply row_decoded_column integerGrams directData pair0565 pair1327
    1327 pair_query1327.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0565 pair1327
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0565 pair1327
      8 65 23 62 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0565.permutations pair_query1327.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0565 pair1327
        565 1327 118 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0565 pair_query1327
        holo_map118 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 23 62 65
        102 2 1 7 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0559 ordered_query4219
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 62 23 65
        16 1 5 8 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0598 ordered_query1606
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0208 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 23 62 8
        16 1 18 15 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4378 ordered_query4162
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0735 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 62 23 8
        102 2 16 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4417 ordered_query1549
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0458 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0565_1494 :
    rowColumnCheck integerGrams directData pair0565 1494 = true := by
  apply row_decoded_column integerGrams directData pair0565 pair1494
    1494 pair_query1494.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0565 pair1494
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0565 pair1494
      8 65 27 63 0
      0 0 0 0
      pair_query0565.permutations pair_query1494.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0565 pair1494
        565 1494 118 3 0 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0565 pair_query1494
        holo_map118 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 27 63 65
        98 2 8 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0563 ordered_query4286
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 63 27 65
        20 2 8 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0599 ordered_query1874
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 27 63 8
        20 2 15 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4382 ordered_query4229
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0439 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 63 27 8
        98 2 16 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4418 ordered_query1817
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0467 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0565_1527 :
    rowColumnCheck integerGrams directData pair0565 1527 = true := by
  apply row_decoded_column integerGrams directData pair0565 pair1527
    1527 pair_query1527.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0565 pair1527
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0565 pair1527
      8 65 28 57 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0565.permutations pair_query1527.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0565 pair1527
        565 1527 118 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0565 pair_query1527
        holo_map118 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 28 57 65
        34 1 5 9 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0564 ordered_query3884
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 57 28 65
        84 2 1 6 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0593 ordered_query1941
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 28 57 8
        84 2 15 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4383 ordered_query3827
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0430 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 57 28 8
        34 1 19 15 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4412 ordered_query1884
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0775 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0565_1569 :
    rowColumnCheck integerGrams directData pair0565 1569 = true := by
  apply row_decoded_column integerGrams directData pair0565 pair1569
    1569 pair_query1569.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0565 pair1569
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0565 pair1569
      8 65 29 61 0
      0 0 0 0
      pair_query0565.permutations pair_query1569.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0565 pair1569
        565 1569 118 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0565 pair_query1569
        holo_map118 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 29 61 65
        38 2 8 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0565 ordered_query4152
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 61 29 65
        80 2 8 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0597 ordered_query2008
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 29 61 8
        80 2 15 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4384 ordered_query4095
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0439 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 61 29 8
        38 2 16 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4416 ordered_query1951
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0467 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0565_1779 :
    rowColumnCheck integerGrams directData pair0565 1779 = true := by
  apply row_decoded_column integerGrams directData pair0565 pair1779
    1779 pair_query1779.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0565 pair1779
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0565 pair1779
      8 65 35 64 0
      0 0 0 0
      pair_query0565.permutations pair_query1779.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0565 pair1779
        565 1779 118 3 0 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0565 pair_query1779
        holo_map118 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 35 64 65
        32 1 5 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0571 ordered_query4353
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 64 35 65
        86 3 0 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0600 ordered_query2410
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 35 64 8
        86 3 12 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4390 ordered_query4296
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 64 35 8
        32 1 29 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4419 ordered_query2353
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1175 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0565_1966 :
    rowColumnCheck integerGrams directData pair0565 1966 = true := by
  apply row_decoded_column integerGrams directData pair0565 pair1966
    1966 pair_query1966.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0565 pair1966
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0565 pair1966
      8 65 42 55 0
      0 0 0 0
      pair_query0565.permutations pair_query1966.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0565 pair1966
        565 1966 118 3 0 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0565 pair_query1966
        holo_map118 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 42 55 65
        1 1 5 28 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0578 ordered_query3750
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 55 42 65
        119 3 0 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0591 ordered_query2879
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 42 55 8
        119 3 17 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4397 ordered_query3693
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 55 42 8
        1 1 38 15 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4410 ordered_query2822
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1535 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0565_2032 :
    rowColumnCheck integerGrams directData pair0565 2032 = true := by
  apply row_decoded_column integerGrams directData pair0565 pair2032
    2032 pair_query2032.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0565 pair2032
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0565 pair2032
      8 65 45 52 0
      0 0 0 0
      pair_query0565.permutations pair_query2032.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0565 pair2032
        565 2032 118 3 0 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0565 pair_query2032
        holo_map118 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 45 52 65
        103 3 0 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0581 ordered_query3549
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 52 45 65
        17 1 5 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0588 ordered_query3080
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 45 52 8
        17 1 38 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4400 ordered_query3492
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1535 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 52 45 8
        103 3 17 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4407 ordered_query3023
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0566_0566 :
    rowColumnCheck integerGrams directData pair0566 566 = true := by
  apply row_decoded_column integerGrams directData pair0566 pair0566
    566 pair_query0566.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0566 pair0566
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0566 pair0566
      8 66 8 66 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0566.permutations pair_query0566.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0566 pair0566
        566 566 116 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0566 pair_query0566
        holo_map116 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 8 66 66
        0 0 8 66 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0544 ordered_query4488
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0602 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 66 8 66
        116 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0602 ordered_query0602
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 8 66 8
        116 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query4430 ordered_query4430
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 66 8 8
        0 0 66 8 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query4488 ordered_query0544
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4430 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0566_1241 :
    rowColumnCheck integerGrams directData pair0566 1241 = true := by
  apply row_decoded_column integerGrams directData pair0566 pair1241
    1241 pair_query1241.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0566 pair1241
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0566 pair1241
      8 66 21 65 0
      0 0 0 0
      pair_query0566.permutations pair_query1241.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0566 pair1241
        566 1241 116 3 0 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0566 pair_query1241
        holo_map116 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 21 65 66
        2 1 5 29 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0557 ordered_query4421
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 65 21 66
        118 3 0 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0601 ordered_query1473
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 21 65 8
        118 3 13 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4443 ordered_query4363
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 65 21 8
        2 1 39 15 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4487 ordered_query1415
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1575 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0566_1534 :
    rowColumnCheck integerGrams directData pair0566 1534 = true := by
  apply row_decoded_column integerGrams directData pair0566 pair1534
    1534 pair_query1534.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0566 pair1534
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0566 pair1534
      8 66 28 64 0
      0 0 0 0
      pair_query0566.permutations pair_query1534.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0566 pair1534
        566 1534 116 3 0 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0566 pair_query1534
        holo_map116 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 28 64 66
        34 1 5 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0564 ordered_query4354
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 64 28 66
        86 3 0 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0600 ordered_query1942
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 28 64 8
        86 3 13 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4450 ordered_query4296
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 64 28 8
        34 1 39 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4486 ordered_query1884
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1575 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0566_1607 :
    rowColumnCheck integerGrams directData pair0566 1607 = true := by
  apply row_decoded_column integerGrams directData pair0566 pair1607
    1607 pair_query1607.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0566 pair1607
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0566 pair1607
      8 66 30 62 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0566.permutations pair_query1607.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0566 pair1607
        566 1607 116 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0566 pair_query1607
        holo_map116 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 30 62 66
        100 2 1 7 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0566 ordered_query4220
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 62 30 66
        16 1 5 9 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0598 ordered_query2076
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 30 62 8
        16 1 19 15 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4452 ordered_query4162
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0775 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 62 30 8
        100 2 16 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4484 ordered_query2018
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0458 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0566_1746 :
    rowColumnCheck integerGrams directData pair0566 1746 = true := by
  apply row_decoded_column integerGrams directData pair0566 pair1746
    1746 pair_query1746.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0566 pair1746
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0566 pair1746
      8 66 34 63 0
      0 0 0 0
      pair_query0566.permutations pair_query1746.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0566 pair1746
        566 1746 116 3 0 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0566 pair_query1746
        holo_map116 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 34 63 66
        96 2 8 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0570 ordered_query4287
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 63 34 66
        20 2 8 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0599 ordered_query2344
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 34 63 8
        20 2 16 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4456 ordered_query4229
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0467 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 63 34 8
        96 2 16 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4485 ordered_query2286
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0467 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0566_1772 :
    rowColumnCheck integerGrams directData pair0566 1772 = true := by
  apply row_decoded_column integerGrams directData pair0566 pair1772
    1772 pair_query1772.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0566 pair1772
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0566 pair1772
      8 66 35 57 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0566.permutations pair_query1772.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0566 pair1772
        566 1772 116 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0566 pair_query1772
        holo_map116 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 35 57 66
        32 1 5 9 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0571 ordered_query3885
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 57 35 66
        84 2 1 7 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0593 ordered_query2411
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 35 57 8
        84 2 16 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4457 ordered_query3827
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0458 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 57 35 8
        32 1 19 15 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4479 ordered_query2353
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0775 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0566_1807 :
    rowColumnCheck integerGrams directData pair0566 1807 = true := by
  apply row_decoded_column integerGrams directData pair0566 pair1807
    1807 pair_query1807.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0566 pair1807
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0566 pair1807
      8 66 36 61 0
      0 0 0 0
      pair_query0566.permutations pair_query1807.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0566 pair1807
        566 1807 116 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0566 pair_query1807
        holo_map116 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 36 61 66
        36 2 8 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0572 ordered_query4153
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 61 36 66
        80 2 8 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0597 ordered_query2478
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 36 61 8
        80 2 16 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4458 ordered_query4095
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0467 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 61 36 8
        36 2 16 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4483 ordered_query2420
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0467 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0566_1967 :
    rowColumnCheck integerGrams directData pair0566 1967 = true := by
  apply row_decoded_column integerGrams directData pair0566 pair1967
    1967 pair_query1967.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0566 pair1967
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0566 pair1967
      8 66 42 56 0
      0 0 0 0
      pair_query0566.permutations pair_query1967.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0566 pair1967
        566 1967 116 3 0 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0566 pair_query1967
        holo_map116 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 42 56 66
        1 1 5 29 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0578 ordered_query3818
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 56 42 66
        117 3 0 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0592 ordered_query2880
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 42 56 8
        117 3 17 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4464 ordered_query3760
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 56 42 8
        1 1 39 15 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4478 ordered_query2822
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1575 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0566_2053 :
    rowColumnCheck integerGrams directData pair0566 2053 = true := by
  apply row_decoded_column integerGrams directData pair0566 pair2053
    2053 pair_query2053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0566 pair2053
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0566 pair2053
      8 66 46 52 0
      0 0 0 0
      pair_query0566.permutations pair_query2053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0566 pair2053
        566 2053 116 3 0 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0566 pair_query2053
        holo_map116 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 46 52 66
        101 3 0 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0582 ordered_query3550
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 52 46 66
        17 1 5 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0588 ordered_query3148
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 46 52 8
        17 1 39 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4468 ordered_query3492
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1575 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 52 46 8
        101 3 17 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4474 ordered_query3090
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
