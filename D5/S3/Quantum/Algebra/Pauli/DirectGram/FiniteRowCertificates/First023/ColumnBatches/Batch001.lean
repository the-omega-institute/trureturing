/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First023/ColumnBatches/Batch001
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First023/ColumnBatches/Batch001.coefficient_1307_2171
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Entries024Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Entries025Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Entries026Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Entries027Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Entries028Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Entries034Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Entries045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Entries046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.MapsAndSupport055
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Pairs055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Pairs055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Pairs055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part04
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part02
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

theorem coefficient_1307_2171 :
    rowColumnCheck integerGrams directData pair1307 2171 = true := by
  apply row_decoded_column integerGrams directData pair1307 pair2171
    2171 pair_query2171.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1307 pair2171
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1307 pair2171
      23 42 52 65 0
      0 0 0 0
      pair_query1307.permutations pair_query2171.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1307 pair2171
        1307 2171 103 3 1 7 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1307 pair_query2171
        holo_map103 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 52 65 42
        119 3 1 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1593 ordered_query4397
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 65 52 42
        16 1 8 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1606 ordered_query3526
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0345 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 52 65 23
        16 1 35 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2866 ordered_query4378
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1418 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 65 52 23
        119 3 14 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2879 ordered_query3507
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1307_2207 :
    rowColumnCheck integerGrams directData pair1307 2207 = true := by
  apply row_decoded_column integerGrams directData pair1307 pair2207
    2207 pair_query2207.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1307 pair2207
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1307 pair2207
      23 42 55 62 0
      0 0 0 0
      pair_query1307.permutations pair_query2207.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1307 pair2207
        1307 2207 103 3 1 8 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1307 pair_query2207
        holo_map103 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 55 62 42
        17 1 8 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1596 ordered_query4196
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0355 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 62 55 42
        118 3 1 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1603 ordered_query3727
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 55 62 23
        118 3 16 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2869 ordered_query4177
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 62 55 23
        17 1 25 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2876 ordered_query3708
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1018 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1308_0771 :
    rowColumnCheck integerGrams directData pair1308 771 = true := by
  apply row_decoded_column integerGrams directData pair1308 pair0771
    771 pair_query0771.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1308 pair0771
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1308 pair0771
      23 43 12 45 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query1308.permutations pair_query0771.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1308 pair0771
        1308 771 99 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1308 pair_query0771
        holo_map099 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 12 45 43
        98 2 10 14 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1553 ordered_query3058
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0294 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 45 12 43
        1 1 8 6 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1586 ordered_query0847
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0326 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 12 45 23
        1 1 16 18 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query2893 ordered_query3038
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0658 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 45 12 23
        98 2 5 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2926 ordered_query0827
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0141 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_1308_1267 :
    rowColumnCheck integerGrams directData pair1308 1267 = true := by
  apply row_decoded_column integerGrams directData pair1308 pair1267
    1267 pair_query1267.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1308 pair1267
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1308 pair1267
      23 43 22 46 0
      0 0 0 0
      pair_query1308.permutations pair_query1267.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1308 pair1267
        1308 1267 99 3 1 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1308 pair_query1267
        holo_map099 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 22 46 43
        96 2 20 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1563 ordered_query3125
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0574 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 46 22 43
        3 2 8 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1587 ordered_query1517
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 22 46 23
        3 2 16 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2903 ordered_query3105
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0467 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 46 22 23
        96 2 5 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2927 ordered_query1497
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0165 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1308_1308 :
    rowColumnCheck integerGrams directData pair1308 1308 = true := by
  apply row_decoded_column integerGrams directData pair1308 pair1308
    1308 pair_query1308.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1308 pair1308
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1308 pair1308
      23 43 23 43 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query1308.permutations pair_query1308.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1308 pair1308
        1308 1308 99 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query1308 pair_query1308
        holo_map099 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 23 43 43
        0 0 23 43 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1564 ordered_query2924
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1584 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 43 23 43
        99 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query1584 ordered_query1584
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 23 43 23
        99 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query2904 ordered_query2904
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 43 23 23
        0 0 43 23 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query2924 ordered_query1564
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2904 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_1308_1473 :
    rowColumnCheck integerGrams directData pair1308 1473 = true := by
  apply row_decoded_column integerGrams directData pair1308 pair1473
    1473 pair_query1473.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1308 pair1473
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1308 pair1473
      23 43 27 42 0
      0 0 0 0
      pair_query1308.permutations pair_query1473.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1308 pair1473
        1308 1473 99 3 1 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1308 pair_query1473
        holo_map099 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 27 42 43
        4 1 5 27 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1568 ordered_query2857
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 42 27 43
        103 3 1 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1583 ordered_query1852
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 27 42 23
        103 3 10 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2908 ordered_query2837
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 42 27 23
        4 1 37 15 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2923 ordered_query1832
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1495 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1308_1511 :
    rowColumnCheck integerGrams directData pair1308 1511 = true := by
  apply row_decoded_column integerGrams directData pair1308 pair1511
    1511 pair_query1511.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1308 pair1511
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1308 pair1511
      23 43 28 41 0
      0 0 0 0
      pair_query1308.permutations pair_query1511.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1308 pair1511
        1308 1511 99 3 1 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1308 pair_query1511
        holo_map099 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 28 41 43
        68 1 5 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1569 ordered_query2790
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 41 28 43
        39 3 1 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1582 ordered_query1919
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 28 41 23
        39 3 10 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2909 ordered_query2770
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 41 28 23
        68 1 37 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2922 ordered_query1899
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1495 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1308_1545 :
    rowColumnCheck integerGrams directData pair1308 1545 = true := by
  apply row_decoded_column integerGrams directData pair1308 pair1545
    1545 pair_query1545.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1308 pair1545
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1308 pair1545
      23 43 29 37 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query1308.permutations pair_query1545.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1308 pair1545
        1308 1545 99 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1308 pair_query1545
        holo_map099 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 29 37 43
        64 1 5 7 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1570 ordered_query2522
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0207 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 37 29 43
        35 2 1 7 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1578 ordered_query1986
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 29 37 23
        35 2 16 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2910 ordered_query2502
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0458 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 37 29 23
        64 1 17 15 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query2918 ordered_query1966
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0695 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_1308_1790 :
    rowColumnCheck integerGrams directData pair1308 1790 = true := by
  apply row_decoded_column integerGrams directData pair1308 pair1790
    1790 pair_query1790.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1308 pair1790
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1308 pair1790
      23 43 36 44 0
      0 0 0 0
      pair_query1308.permutations pair_query1790.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1308 pair1790
        1308 1790 99 3 1 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1308 pair_query1790
        holo_map099 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 36 44 43
        66 2 20 14 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1577 ordered_query2991
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0574 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 44 36 43
        33 2 8 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1585 ordered_query2455
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 36 44 23
        33 2 16 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2917 ordered_query2971
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0467 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 44 36 23
        66 2 5 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2925 ordered_query2435
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0165 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1308_2185 :
    rowColumnCheck integerGrams directData pair1308 2185 = true := by
  apply row_decoded_column integerGrams directData pair1308 pair2185
    2185 pair_query2185.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1308 pair2185
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1308 pair2185
      23 43 53 65 0
      0 0 0 0
      pair_query1308.permutations pair_query2185.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1308 pair2185
        1308 2185 99 3 1 7 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1308 pair_query2185
        holo_map099 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 53 65 43
        115 3 1 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1594 ordered_query4398
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 65 53 43
        16 1 8 26 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1606 ordered_query3594
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0346 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 53 65 23
        16 1 36 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2934 ordered_query4378
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1458 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 65 53 23
        115 3 14 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2946 ordered_query3574
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1308_2208 :
    rowColumnCheck integerGrams directData pair1308 2208 = true := by
  apply row_decoded_column integerGrams directData pair1308 pair2208
    2208 pair_query2208.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1308 pair2208
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1308 pair2208
      23 43 55 63 0
      0 0 0 0
      pair_query1308.permutations pair_query2208.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1308 pair2208
        1308 2208 99 3 1 8 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1308 pair_query2208
        holo_map099 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 55 63 43
        17 1 8 36 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1596 ordered_query4264
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0356 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 63 55 43
        114 3 1 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1604 ordered_query3728
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 55 63 23
        114 3 16 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2936 ordered_query4244
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 63 55 23
        17 1 26 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2944 ordered_query3708
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1058 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1309_0046 :
    rowColumnCheck integerGrams directData pair1309 46 = true := by
  apply row_decoded_column integerGrams directData pair1309 pair0046
    46 pair_query0046.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1309 pair0046
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1309 pair0046
      23 44 0 46 0
      0 0 0 0
      pair_query1309.permutations pair_query0046.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1309 pair0046
        1309 46 33 2 8 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1309 pair_query0046
        holo_map033 holo_dim2 holo_nums2
        entry_holo2_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 0 46 44
        34 1 10 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1541 ordered_query3126
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0437 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 46 0 44
        3 2 8 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1587 ordered_query0044
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 0 46 23
        3 2 17 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2948 ordered_query3105
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0495 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 46 0 23
        34 1 27 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2994 ordered_query0023
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1080 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1309_0981 :
    rowColumnCheck integerGrams directData pair1309 981 = true := by
  apply row_decoded_column integerGrams directData pair1309 pair0981
    981 pair_query0981.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1309 pair0981
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1309 pair0981
      23 44 16 45 (-184442809528552495319483134050)
      (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325)
      pair_query1309.permutations pair_query0981.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1309 pair0981
        1309 981 33 2 8 9 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query1309 pair_query0981
        holo_map033 holo_dim2 holo_nums2
        entry_holo2_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 16 45 44
        32 1 20 27 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query1557 ordered_query3059
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0827 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 45 16 44
        1 1 8 7 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query1586 ordered_query1116
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0327 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 16 45 23
        1 1 17 18 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query2964 ordered_query3038
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0698 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 45 16 23
        32 1 37 30 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query2993 ordered_query1095
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1510 (by decide +kernel))
  · exact scalar030_02

theorem coefficient_1309_1309 :
    rowColumnCheck integerGrams directData pair1309 1309 = true := by
  apply row_decoded_column integerGrams directData pair1309 pair1309
    1309 pair_query1309.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1309 pair1309
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1309 pair1309
      23 44 23 44 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query1309.permutations pair_query1309.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1309 pair1309
        1309 1309 33 2 8 8 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query1309 pair_query1309
        holo_map033 holo_dim2 holo_nums2
        entry_holo2_0120 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 23 44 44
        0 0 23 44 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query1564 ordered_query2992
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1585 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 44 23 44
        33 2 8 8 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query1585 ordered_query1585
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 23 44 23
        33 2 19 19 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query2971 ordered_query2971
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0551 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 44 23 23
        0 0 44 23 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query2992 ordered_query1564
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2971 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_1309_1582 :
    rowColumnCheck integerGrams directData pair1309 1582 = true := by
  apply row_decoded_column integerGrams directData pair1309 pair1582
    1582 pair_query1582.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1309 pair1582
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1309 pair1582
      23 44 30 37 0
      0 0 0 0
      pair_query1309.permutations pair_query1582.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1309 pair1582
        1309 1582 33 2 8 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1309 pair_query1582
        holo_map033 holo_dim2 holo_nums2
        entry_holo2_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 30 37 44
        2 1 20 7 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1571 ordered_query2523
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0807 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 37 30 44
        35 2 1 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1578 ordered_query2054
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 30 37 23
        35 2 18 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2978 ordered_query2502
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0514 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 37 30 23
        2 1 17 30 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2985 ordered_query2033
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0710 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1309_1619 :
    rowColumnCheck integerGrams directData pair1309 1619 = true := by
  apply row_decoded_column integerGrams directData pair1309 pair1619
    1619 pair_query1619.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1309 pair1619
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1309 pair1619
      23 44 31 38 0
      0 0 0 0
      pair_query1309.permutations pair_query1619.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1309 pair1619
        1309 1619 33 2 8 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1309 pair_query1619
        holo_map033 holo_dim2 holo_nums2
        entry_holo2_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 31 38 44
        10 2 20 5 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1572 ordered_query2590
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0565 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 38 31 44
        43 3 1 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1579 ordered_query2121
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 31 38 23
        43 3 12 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2979 ordered_query2569
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 38 31 23
        10 2 14 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2986 ordered_query2100
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0417 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1309_1655 :
    rowColumnCheck integerGrams directData pair1309 1655 = true := by
  apply row_decoded_column integerGrams directData pair1309 pair1655
    1655 pair_query1655.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1309 pair1655
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1309 pair1655
      23 44 32 39 0
      0 0 0 0
      pair_query1309.permutations pair_query1655.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1309 pair1655
        1309 1655 33 2 8 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1309 pair_query1655
        holo_map033 holo_dim2 holo_nums2
        entry_holo2_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 32 39 44
        138 2 20 5 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1573 ordered_query2657
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0565 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 39 32 44
        171 3 1 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1580 ordered_query2188
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 32 39 23
        171 3 12 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2980 ordered_query2636
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 39 32 23
        138 2 14 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2987 ordered_query2167
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0417 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1309_1690 :
    rowColumnCheck integerGrams directData pair1309 1690 = true := by
  apply row_decoded_column integerGrams directData pair1309 pair1690
    1690 pair_query1690.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1309 pair1690
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1309 pair1690
      23 44 33 40 0
      0 0 0 0
      pair_query1309.permutations pair_query1690.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1309 pair1690
        1309 1690 33 2 8 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1309 pair_query1690
        holo_map033 holo_dim2 holo_nums2
        entry_holo2_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 33 40 44
        130 2 20 5 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1574 ordered_query2724
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0565 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 40 33 44
        163 3 1 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1581 ordered_query2255
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 33 40 23
        163 3 12 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2981 ordered_query2703
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 40 33 23
        130 2 14 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2988 ordered_query2234
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0417 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1309_1724 :
    rowColumnCheck integerGrams directData pair1309 1724 = true := by
  apply row_decoded_column integerGrams directData pair1309 pair1724
    1724 pair_query1724.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1309 pair1724
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1309 pair1724
      23 44 34 41 0
      0 0 0 0
      pair_query1309.permutations pair_query1724.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1309 pair1724
        1309 1724 33 2 8 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1309 pair_query1724
        holo_map033 holo_dim2 holo_nums2
        entry_holo2_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 34 41 44
        6 2 20 5 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1575 ordered_query2791
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0565 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 41 34 44
        39 3 1 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1582 ordered_query2322
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 34 41 23
        39 3 12 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2982 ordered_query2770
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 41 34 23
        6 2 14 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2989 ordered_query2301
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0417 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1309_1757 :
    rowColumnCheck integerGrams directData pair1309 1757 = true := by
  apply row_decoded_column integerGrams directData pair1309 pair1757
    1757 pair_query1757.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1309 pair1757
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1309 pair1757
      23 44 35 42 0
      0 0 0 0
      pair_query1309.permutations pair_query1757.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1309 pair1757
        1309 1757 33 2 8 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1309 pair_query1757
        holo_map033 holo_dim2 holo_nums2
        entry_holo2_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 35 42 44
        70 2 20 5 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1576 ordered_query2858
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0565 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 42 35 44
        103 3 1 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1583 ordered_query2389
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 35 42 23
        103 3 12 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2983 ordered_query2837
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 42 35 23
        70 2 14 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2990 ordered_query2368
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0417 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1309_1789 :
    rowColumnCheck integerGrams directData pair1309 1789 = true := by
  apply row_decoded_column integerGrams directData pair1309 pair1789
    1789 pair_query1789.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1309 pair1789
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1309 pair1789
      23 44 36 43 0
      0 0 0 0
      pair_query1309.permutations pair_query1789.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1309 pair1789
        1309 1789 33 2 8 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1309 pair_query1789
        holo_map033 holo_dim2 holo_nums2
        entry_holo2_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 36 43 44
        66 2 20 5 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1577 ordered_query2925
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0565 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 43 36 44
        99 3 1 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1584 ordered_query2456
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 36 43 23
        99 3 12 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2984 ordered_query2904
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 43 36 23
        66 2 14 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2991 ordered_query2435
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0417 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1309_2087 :
    rowColumnCheck integerGrams directData pair1309 2087 = true := by
  apply row_decoded_column integerGrams directData pair1309 pair2087
    2087 pair_query2087.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1309 pair2087
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1309 pair2087
      23 44 47 66 181455657647865285794310501300
      (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730)
      pair_query1309.permutations pair_query2087.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1309 pair2087
        1309 2087 33 2 8 10 14
        (-1) 1 (-181455657647865285794310501300) 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query1309 pair_query2087
        holo_map033 holo_dim2 holo_nums2
        entry_holo2_0122 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 47 66 44
        51 2 1 27 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query1588 ordered_query4466
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 66 47 44
        18 2 8 20 28
        1 (-1) 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query1607 ordered_query3193
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 47 66 23
        18 2 25 19 28
        (-1) 1 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query2995 ordered_query4445
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0719 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 66 47 23
        51 2 22 10 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query3014 ordered_query3172
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0626 (by decide +kernel))
  · exact scalar047_00

theorem coefficient_1309_2198 :
    rowColumnCheck integerGrams directData pair1309 2198 = true := by
  apply row_decoded_column integerGrams directData pair1309 pair2198
    2198 pair_query2198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1309 pair2198
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1309 pair2198
      23 44 54 65 0
      0 0 0 0
      pair_query1309.permutations pair_query2198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1309 pair2198
        1309 2198 33 2 8 13 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1309 pair_query2198
        holo_map033 holo_dim2 holo_nums2
        entry_holo2_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 54 65 44
        49 2 8 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1595 ordered_query4399
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 65 54 44
        16 1 8 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1606 ordered_query3662
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0347 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 54 65 23
        16 1 37 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3002 ordered_query4378
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1498 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 65 54 23
        49 2 23 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3013 ordered_query3641
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0663 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1309_2209 :
    rowColumnCheck integerGrams directData pair1309 2209 = true := by
  apply row_decoded_column integerGrams directData pair1309 pair2209
    2209 pair_query2209.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1309 pair2209
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1309 pair2209
      23 44 55 64 0
      0 0 0 0
      pair_query1309.permutations pair_query2209.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1309 pair2209
        1309 2209 33 2 8 12 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1309 pair_query2209
        holo_map033 holo_dim2 holo_nums2
        entry_holo2_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 55 64 44
        17 1 8 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1596 ordered_query4332
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0357 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 64 55 44
        48 2 8 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1605 ordered_query3729
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 55 64 23
        48 2 27 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3003 ordered_query4311
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0775 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 64 55 23
        17 1 27 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3012 ordered_query3708
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1098 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1309_2213 :
    rowColumnCheck integerGrams directData pair1309 2213 = true := by
  apply row_decoded_column integerGrams directData pair1309 pair2213
    2213 pair_query2213.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1309 pair2213
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1309 pair2213
      23 44 56 57 (-181455657647865285794310501300)
      34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675
      pair_query1309.permutations pair_query2213.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1309 pair2213
        1309 2213 33 2 8 11 14
        (-1) 1 181455657647865285794310501300 (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query1309 pair_query2213
        holo_map033 holo_dim2 holo_nums2
        entry_holo2_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 56 57 44
        19 2 8 24 28
        1 (-1) (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query1597 ordered_query3863
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 57 56 44
        50 2 1 23 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query1598 ordered_query3796
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 56 57 23
        50 2 26 10 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query3004 ordered_query3842
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0738 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 57 56 23
        19 2 21 19 28
        (-1) 1 (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query3005 ordered_query3775
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0607 (by decide +kernel))
  · exact scalar030_01

theorem coefficient_1310_0037 :
    rowColumnCheck integerGrams directData pair1310 37 = true := by
  apply row_decoded_column integerGrams directData pair1310 pair0037
    37 pair_query0037.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1310 pair0037
    23865452385123749400000000000 0 4
    ((-4375064988034342296894599400) + ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1310 pair0037
      23 45 0 37 (-4375064988034342296894599400)
      (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670)
      pair_query1310.permutations pair_query0037.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1310 pair0037
        1310 37 1 1 8 0 20
        1 1 (-4375064988034342296894599400) (-4375064988034342296894599400)
        _ _ IntegerQuarticData.holo1 pair_query1310 pair_query0037
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 0 37 45
        34 1 10 7 40
        1 1 (-35964312992178502628690843850) (-35964312992178502628690843850) IntegerQuarticData.mixed1
        ordered_query1541 ordered_query2524
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0407 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 37 0 45
        35 2 1 0 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query1578 ordered_query0045
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 0 37 23
        35 2 17 10 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query3015 ordered_query2502
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0486 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 37 0 23
        34 1 17 0 40
        1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1
        ordered_query3052 ordered_query0023
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0680 (by decide +kernel))
  · exact scalar057_05

theorem coefficient_1310_0104 :
    rowColumnCheck integerGrams directData pair1310 104 = true := by
  apply row_decoded_column integerGrams directData pair1310 pair0104
    104 pair_query0104.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1310 pair0104
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1310 pair0104
      23 45 1 38 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1310.permutations pair_query0104.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1310 pair0104
        1310 104 1 1 8 1 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1310 pair_query0104
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 1 38 45
        42 2 10 5 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1542 ordered_query2591
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 38 1 45
        43 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query1579 ordered_query0112
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 1 38 23
        43 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3016 ordered_query2569
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 38 1 23
        42 2 14 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3053 ordered_query0090
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0393 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1310_0170 :
    rowColumnCheck integerGrams directData pair1310 170 = true := by
  apply row_decoded_column integerGrams directData pair1310 pair0170
    170 pair_query0170.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1310 pair0170
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1310 pair0170
      23 45 2 39 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1310.permutations pair_query0170.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1310 pair0170
        1310 170 1 1 8 2 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1310 pair_query0170
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 2 39 45
        170 2 10 5 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1543 ordered_query2658
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 39 2 45
        171 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query1580 ordered_query0179
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 2 39 23
        171 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3017 ordered_query2636
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 39 2 23
        170 2 14 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3054 ordered_query0157
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0393 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1310_0235 :
    rowColumnCheck integerGrams directData pair1310 235 = true := by
  apply row_decoded_column integerGrams directData pair1310 pair0235
    235 pair_query0235.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1310 pair0235
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1310 pair0235
      23 45 3 40 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1310.permutations pair_query0235.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1310 pair0235
        1310 235 1 1 8 3 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1310 pair_query0235
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 3 40 45
        162 2 10 5 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1544 ordered_query2725
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 40 3 45
        163 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query1581 ordered_query0246
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 3 40 23
        163 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3018 ordered_query2703
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 40 3 23
        162 2 14 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3055 ordered_query0224
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0393 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1310_0299 :
    rowColumnCheck integerGrams directData pair1310 299 = true := by
  apply row_decoded_column integerGrams directData pair1310 pair0299
    299 pair_query0299.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1310 pair0299
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1310 pair0299
      23 45 4 41 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1310.permutations pair_query0299.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1310 pair0299
        1310 299 1 1 8 4 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1310 pair_query0299
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 4 41 45
        38 2 10 5 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1545 ordered_query2792
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 41 4 45
        39 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query1582 ordered_query0313
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 4 41 23
        39 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3019 ordered_query2770
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 41 4 23
        38 2 14 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3056 ordered_query0291
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0393 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1310_0542 :
    rowColumnCheck integerGrams directData pair1310 542 = true := by
  apply row_decoded_column integerGrams directData pair1310 pair0542
    542 pair_query0542.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1310 pair0542
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1310 pair0542
      23 45 8 42 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1310.permutations pair_query0542.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1310 pair0542
        1310 542 1 1 8 5 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1310 pair_query0542
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 8 42 45
        102 2 10 5 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1549 ordered_query2859
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 42 8 45
        103 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query1583 ordered_query0581
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 8 42 23
        103 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3023 ordered_query2837
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 42 8 23
        102 2 14 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3057 ordered_query0559
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0393 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1310_0769 :
    rowColumnCheck integerGrams directData pair1310 769 = true := by
  apply row_decoded_column integerGrams directData pair1310 pair0769
    769 pair_query0769.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1310 pair0769
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1310 pair0769
      23 45 12 43 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1310.permutations pair_query0769.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1310 pair0769
        1310 769 1 1 8 6 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1310 pair_query0769
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 12 43 45
        98 2 10 5 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1553 ordered_query2926
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 43 12 45
        99 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query1584 ordered_query0849
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 12 43 23
        99 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3027 ordered_query2904
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 43 12 23
        98 2 14 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3058 ordered_query0827
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0393 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1310_0980 :
    rowColumnCheck integerGrams directData pair1310 980 = true := by
  apply row_decoded_column integerGrams directData pair1310 pair0980
    980 pair_query0980.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1310 pair0980
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1310 pair0980
      23 45 16 44 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query1310.permutations pair_query0980.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1310 pair0980
        1310 980 1 1 8 7 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query1310 pair_query0980
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 16 44 45
        32 1 20 37 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query1557 ordered_query2993
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0837 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 44 16 45
        33 2 8 9 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query1585 ordered_query1117
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 16 44 23
        33 2 18 19 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query3031 ordered_query2971
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0523 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 44 16 23
        32 1 27 30 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query3059 ordered_query1095
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1110 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_1310_1310 :
    rowColumnCheck integerGrams directData pair1310 1310 = true := by
  apply row_decoded_column integerGrams directData pair1310 pair1310
    1310 pair_query1310.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1310 pair1310
    23865452385123749400000000000 16 4
    (216693743492077617554804555540 + ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1310 pair1310
      23 45 23 45 216693743492077617554804555540
      (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520)
      pair_query1310.permutations pair_query1310.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1310 pair1310
        1310 1310 1 1 8 8 20
        1 1 216693743492077617554804555540 216693743492077617554804555540
        _ _ IntegerQuarticData.holo1 pair_query1310 pair_query1310
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 23 45 45
        0 0 23 45 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query1564 ordered_query3060
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1586 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 45 23 45
        1 1 8 8 40
        1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1
        ordered_query1586 ordered_query1586
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0328 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 23 45 23
        1 1 18 18 40
        1 1 61196694236783576917137692000 61196694236783576917137692000 IntegerQuarticData.mixed1
        ordered_query3038 ordered_query3038
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0738 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 45 23 23
        0 0 45 23 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query3060 ordered_query1564
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3038 (by decide +kernel))
  · exact scalar057_06

theorem coefficient_1310_1591 :
    rowColumnCheck integerGrams directData pair1310 1591 = true := by
  apply row_decoded_column integerGrams directData pair1310 pair1591
    1591 pair_query1591.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1310 pair1591
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1310 pair1591
      23 45 30 46 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query1310.permutations pair_query1591.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1310 pair1591
        1310 1591 1 1 8 9 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query1310 pair_query1591
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 30 46 45
        2 1 20 37 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query1571 ordered_query3127
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0837 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 46 30 45
        3 2 8 9 28
        1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query1587 ordered_query2055
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 30 46 23
        3 2 18 19 28
        1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query3045 ordered_query3105
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0523 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 46 30 23
        2 1 27 30 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query3061 ordered_query2033
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1110 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_1310_2078 :
    rowColumnCheck integerGrams directData pair1310 2078 = true := by
  apply row_decoded_column integerGrams directData pair1310 pair2078
    2078 pair_query2078.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1310 pair2078
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1310 pair2078
      23 45 47 57 0
      0 0 0 0
      pair_query1310.permutations pair_query2078.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1310 pair2078
        1310 2078 1 1 8 10 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1310 pair_query2078
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 47 57 45
        51 2 1 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1588 ordered_query3864
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 57 47 45
        50 2 1 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1598 ordered_query3194
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 47 57 23
        50 2 25 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3062 ordered_query3842
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0710 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 57 47 23
        51 2 21 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3072 ordered_query3172
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0598 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1310_2098 :
    rowColumnCheck integerGrams directData pair1310 2098 = true := by
  apply row_decoded_column integerGrams directData pair1310 pair2098
    2098 pair_query2098.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1310 pair2098
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1310 pair2098
      23 45 48 58 0
      0 0 0 0
      pair_query1310.permutations pair_query2098.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1310 pair2098
        1310 2098 1 1 8 11 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1310 pair_query2098
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 48 58 45
        59 3 1 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1589 ordered_query3931
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 58 48 45
        58 3 1 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1599 ordered_query3261
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 48 58 23
        58 3 17 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3063 ordered_query3909
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 58 48 23
        59 3 15 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3073 ordered_query3239
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1310_2117 :
    rowColumnCheck integerGrams directData pair1310 2117 = true := by
  apply row_decoded_column integerGrams directData pair1310 pair2117
    2117 pair_query2117.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1310 pair2117
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1310 pair2117
      23 45 49 59 0
      0 0 0 0
      pair_query1310.permutations pair_query2117.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1310 pair2117
        1310 2117 1 1 8 12 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1310 pair_query2117
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 49 59 45
        187 3 1 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1590 ordered_query3998
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 59 49 45
        186 3 1 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1600 ordered_query3328
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 49 59 23
        186 3 17 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3064 ordered_query3976
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 59 49 23
        187 3 15 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3074 ordered_query3306
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1310_2135 :
    rowColumnCheck integerGrams directData pair1310 2135 = true := by
  apply row_decoded_column integerGrams directData pair1310 pair2135
    2135 pair_query2135.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1310 pair2135
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1310 pair2135
      23 45 50 60 0
      0 0 0 0
      pair_query1310.permutations pair_query2135.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1310 pair2135
        1310 2135 1 1 8 13 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1310 pair_query2135
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 50 60 45
        179 3 1 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1591 ordered_query4065
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 60 50 45
        178 3 1 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1601 ordered_query3395
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 50 60 23
        178 3 17 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3065 ordered_query4043
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 60 50 23
        179 3 15 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3075 ordered_query3373
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1310_2152 :
    rowColumnCheck integerGrams directData pair1310 2152 = true := by
  apply row_decoded_column integerGrams directData pair1310 pair2152
    2152 pair_query2152.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1310 pair2152
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1310 pair2152
      23 45 51 61 0
      0 0 0 0
      pair_query1310.permutations pair_query2152.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1310 pair2152
        1310 2152 1 1 8 14 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1310 pair_query2152
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 51 61 45
        55 3 1 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1592 ordered_query4132
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 61 51 45
        54 3 1 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1602 ordered_query3462
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 51 61 23
        54 3 17 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3066 ordered_query4110
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 61 51 23
        55 3 15 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3076 ordered_query3440
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1310_2168 :
    rowColumnCheck integerGrams directData pair1310 2168 = true := by
  apply row_decoded_column integerGrams directData pair1310 pair2168
    2168 pair_query2168.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1310 pair2168
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1310 pair2168
      23 45 52 62 0
      0 0 0 0
      pair_query1310.permutations pair_query2168.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1310 pair2168
        1310 2168 1 1 8 15 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1310 pair_query2168
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 52 62 45
        119 3 1 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1593 ordered_query4199
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 62 52 45
        118 3 1 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1603 ordered_query3529
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 52 62 23
        118 3 17 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3067 ordered_query4177
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 62 52 23
        119 3 15 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3077 ordered_query3507
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1310_2183 :
    rowColumnCheck integerGrams directData pair1310 2183 = true := by
  apply row_decoded_column integerGrams directData pair1310 pair2183
    2183 pair_query2183.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1310 pair2183
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1310 pair2183
      23 45 53 63 0
      0 0 0 0
      pair_query1310.permutations pair_query2183.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1310 pair2183
        1310 2183 1 1 8 16 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1310 pair_query2183
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 53 63 45
        115 3 1 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1594 ordered_query4266
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 63 53 45
        114 3 1 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1604 ordered_query3596
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 53 63 23
        114 3 17 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3068 ordered_query4244
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 63 53 23
        115 3 15 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3078 ordered_query3574
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1310_2197 :
    rowColumnCheck integerGrams directData pair1310 2197 = true := by
  apply row_decoded_column integerGrams directData pair1310 pair2197
    2197 pair_query2197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1310 pair2197
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1310 pair2197
      23 45 54 64 0
      0 0 0 0
      pair_query1310.permutations pair_query2197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1310 pair2197
        1310 2197 1 1 8 17 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1310 pair_query2197
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 54 64 45
        49 2 8 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1595 ordered_query4333
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 64 54 45
        48 2 8 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1605 ordered_query3663
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 54 64 23
        48 2 26 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3069 ordered_query4311
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0747 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 64 54 23
        49 2 22 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3079 ordered_query3641
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0635 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1310_2210 :
    rowColumnCheck integerGrams directData pair1310 2210 = true := by
  apply row_decoded_column integerGrams directData pair1310 pair2210
    2210 pair_query2210.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1310 pair2210
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1310 pair2210
      23 45 55 65 0
      0 0 0 0
      pair_query1310.permutations pair_query2210.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1310 pair2210
        1310 2210 1 1 8 18 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1310 pair_query2210
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 55 65 45
        17 1 8 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1596 ordered_query4400
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0358 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 65 55 45
        16 1 8 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1606 ordered_query3730
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0348 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 55 65 23
        16 1 38 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3070 ordered_query4378
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1538 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 65 55 23
        17 1 28 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3080 ordered_query3708
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1138 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1310_2222 :
    rowColumnCheck integerGrams directData pair1310 2222 = true := by
  apply row_decoded_column integerGrams directData pair1310 pair2222
    2222 pair_query2222.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1310 pair2222
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1310 pair2222
      23 45 56 66 0
      0 0 0 0
      pair_query1310.permutations pair_query2222.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1310 pair2222
        1310 2222 1 1 8 19 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1310 pair_query2222
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 56 66 45
        19 2 8 27 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1597 ordered_query4467
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 66 56 45
        18 2 8 23 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1607 ordered_query3797
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 56 66 23
        18 2 26 19 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3071 ordered_query4445
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0747 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 66 56 23
        19 2 22 19 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3081 ordered_query3775
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0635 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1311_0044 :
    rowColumnCheck integerGrams directData pair1311 44 = true := by
  apply row_decoded_column integerGrams directData pair1311 pair0044
    44 pair_query0044.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1311 pair0044
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1311 pair0044
      23 46 0 44 0
      0 0 0 0
      pair_query1311.permutations pair_query0044.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1311 pair0044
        1311 44 3 2 8 0 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1311 pair_query0044
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 0 44 46
        34 1 10 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1541 ordered_query2994
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0427 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 44 0 46
        33 2 8 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1585 ordered_query0046
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 0 44 23
        33 2 17 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3082 ordered_query2971
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0495 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 44 0 23
        34 1 37 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3126 ordered_query0023
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1480 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1311_0973 :
    rowColumnCheck integerGrams directData pair1311 973 = true := by
  apply row_decoded_column integerGrams directData pair1311 pair0973
    973 pair_query0973.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1311 pair0973
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1311 pair0973
      23 46 16 37 0
      0 0 0 0
      pair_query1311.permutations pair_query0973.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1311 pair0973
        1311 973 3 2 8 1 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1311 pair_query0973
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 16 37 46
        32 1 20 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1557 ordered_query2525
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0807 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 37 16 46
        35 2 1 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1578 ordered_query1118
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 16 37 23
        35 2 19 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3098 ordered_query2502
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0542 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 37 16 23
        32 1 17 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3119 ordered_query1095
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0710 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1311_1024 :
    rowColumnCheck integerGrams directData pair1311 1024 = true := by
  apply row_decoded_column integerGrams directData pair1311 pair1024
    1024 pair_query1024.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1311 pair1024
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1311 pair1024
      23 46 17 38 0
      0 0 0 0
      pair_query1311.permutations pair_query1024.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1311 pair1024
        1311 1024 3 2 8 2 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1311 pair_query1024
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 17 38 46
        40 2 20 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1558 ordered_query2592
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0565 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 38 17 46
        43 3 1 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1579 ordered_query1185
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 17 38 23
        43 3 13 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3099 ordered_query2569
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 38 17 23
        40 2 14 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3120 ordered_query1162
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0417 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1311_1074 :
    rowColumnCheck integerGrams directData pair1311 1074 = true := by
  apply row_decoded_column integerGrams directData pair1311 pair1074
    1074 pair_query1074.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1311 pair1074
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1311 pair1074
      23 46 18 39 0
      0 0 0 0
      pair_query1311.permutations pair_query1074.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1311 pair1074
        1311 1074 3 2 8 3 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1311 pair_query1074
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 18 39 46
        168 2 20 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1559 ordered_query2659
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0565 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 39 18 46
        171 3 1 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1580 ordered_query1252
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 18 39 23
        171 3 13 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3100 ordered_query2636
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 39 18 23
        168 2 14 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3121 ordered_query1229
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0417 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1311_1123 :
    rowColumnCheck integerGrams directData pair1311 1123 = true := by
  apply row_decoded_column integerGrams directData pair1311 pair1123
    1123 pair_query1123.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1311 pair1123
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1311 pair1123
      23 46 19 40 0
      0 0 0 0
      pair_query1311.permutations pair_query1123.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1311 pair1123
        1311 1123 3 2 8 4 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1311 pair_query1123
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 19 40 46
        160 2 20 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1560 ordered_query2726
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0565 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 40 19 46
        163 3 1 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1581 ordered_query1319
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 19 40 23
        163 3 13 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3101 ordered_query2703
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 40 19 23
        160 2 14 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3122 ordered_query1296
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0417 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1311_1171 :
    rowColumnCheck integerGrams directData pair1311 1171 = true := by
  apply row_decoded_column integerGrams directData pair1311 pair1171
    1171 pair_query1171.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1311 pair1171
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1311 pair1171
      23 46 20 41 0
      0 0 0 0
      pair_query1311.permutations pair_query1171.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1311 pair1171
        1311 1171 3 2 8 5 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1311 pair_query1171
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 20 41 46
        36 2 20 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1561 ordered_query2793
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0565 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 41 20 46
        39 3 1 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1582 ordered_query1386
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 20 41 23
        39 3 13 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3102 ordered_query2770
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 41 20 23
        36 2 14 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3123 ordered_query1363
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0417 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1311_1218 :
    rowColumnCheck integerGrams directData pair1311 1218 = true := by
  apply row_decoded_column integerGrams directData pair1311 pair1218
    1218 pair_query1218.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1311 pair1218
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1311 pair1218
      23 46 21 42 0
      0 0 0 0
      pair_query1311.permutations pair_query1218.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1311 pair1218
        1311 1218 3 2 8 6 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1311 pair_query1218
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 21 42 46
        100 2 20 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1562 ordered_query2860
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0565 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 42 21 46
        103 3 1 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1583 ordered_query1453
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 21 42 23
        103 3 13 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3103 ordered_query2837
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 42 21 23
        100 2 14 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3124 ordered_query1430
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0417 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1311_1264 :
    rowColumnCheck integerGrams directData pair1311 1264 = true := by
  apply row_decoded_column integerGrams directData pair1311 pair1264
    1264 pair_query1264.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1311 pair1264
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1311 pair1264
      23 46 22 43 0
      0 0 0 0
      pair_query1311.permutations pair_query1264.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1311 pair1264
        1311 1264 3 2 8 7 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1311 pair_query1264
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 22 43 46
        96 2 20 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1563 ordered_query2927
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0565 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 43 22 46
        99 3 1 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1584 ordered_query1520
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 22 43 23
        99 3 13 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3104 ordered_query2904
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 43 22 23
        96 2 14 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3125 ordered_query1497
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0417 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1311_1311 :
    rowColumnCheck integerGrams directData pair1311 1311 = true := by
  apply row_decoded_column integerGrams directData pair1311 pair1311
    1311 pair_query1311.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1311 pair1311
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1311 pair1311
      23 46 23 46 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query1311.permutations pair_query1311.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1311 pair1311
        1311 1311 3 2 8 8 14
        1 1 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query1311 pair_query1311
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0120 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 23 46 46
        0 0 23 46 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query1564 ordered_query3128
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1587 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 46 23 46
        3 2 8 8 28
        1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query1587 ordered_query1587
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 23 46 23
        3 2 19 19 28
        1 1 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query3105 ordered_query3105
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0551 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 46 23 23
        0 0 46 23 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query3128 ordered_query1564
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3105 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_1311_1590 :
    rowColumnCheck integerGrams directData pair1311 1590 = true := by
  apply row_decoded_column integerGrams directData pair1311 pair1590
    1590 pair_query1590.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1311 pair1590
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1311 pair1590
      23 46 30 45 (-184442809528552495319483134050)
      (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325)
      pair_query1311.permutations pair_query1590.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1311 pair1590
        1311 1590 3 2 8 9 14
        1 1 (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query1311 pair_query1590
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 30 45 46
        2 1 20 27 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query1571 ordered_query3061
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0827 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 45 30 46
        1 1 8 9 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query1586 ordered_query2056
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0329 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 30 45 23
        1 1 19 18 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query3112 ordered_query3038
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0778 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 45 30 23
        2 1 37 30 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query3127 ordered_query2033
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1510 (by decide +kernel))
  · exact scalar030_02

theorem coefficient_1311_2085 :
    rowColumnCheck integerGrams directData pair1311 2085 = true := by
  apply row_decoded_column integerGrams directData pair1311 pair2085
    2085 pair_query2085.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1311 pair2085
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1311 pair2085
      23 46 47 64 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query1311.permutations pair_query2085.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1311 pair2085
        1311 2085 3 2 8 10 14
        1 1 (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query1311 pair_query2085
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0122 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 47 64 46
        51 2 1 26 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query1588 ordered_query4334
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 64 47 46
        48 2 8 20 28
        (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query1605 ordered_query3195
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 47 64 23
        48 2 25 19 28
        (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query3129 ordered_query4311
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0719 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 64 47 23
        51 2 23 10 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query3146 ordered_query3172
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0654 (by decide +kernel))
  · exact scalar047_01

theorem coefficient_1311_2190 :
    rowColumnCheck integerGrams directData pair1311 2190 = true := by
  apply row_decoded_column integerGrams directData pair1311 pair2190
    2190 pair_query2190.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1311 pair2190
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1311 pair2190
      23 46 54 57 181455657647865285794310501300
      (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675)
      pair_query1311.permutations pair_query2190.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1311 pair2190
        1311 2190 3 2 8 11 14
        1 1 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query1311 pair_query2190
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 54 57 46
        49 2 8 24 28
        (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query1595 ordered_query3865
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 57 54 46
        50 2 1 22 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query1598 ordered_query3664
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 54 57 23
        50 2 27 10 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query3136 ordered_query3842
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0766 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 57 54 23
        49 2 21 19 28
        (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query3139 ordered_query3641
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0607 (by decide +kernel))
  · exact scalar030_00

theorem coefficient_1311_2211 :
    rowColumnCheck integerGrams directData pair1311 2211 = true := by
  apply row_decoded_column integerGrams directData pair1311 pair2211
    2211 pair_query2211.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1311 pair2211
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1311 pair2211
      23 46 55 66 0
      0 0 0 0
      pair_query1311.permutations pair_query2211.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1311 pair2211
        1311 2211 3 2 8 12 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1311 pair_query2211
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 55 66 46
        17 1 8 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1596 ordered_query4468
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0359 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 66 55 46
        18 2 8 22 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1607 ordered_query3731
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 55 66 23
        18 2 27 19 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3137 ordered_query4445
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0775 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 66 55 23
        17 1 29 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3148 ordered_query3708
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1178 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1311_2221 :
    rowColumnCheck integerGrams directData pair1311 2221 = true := by
  apply row_decoded_column integerGrams directData pair1311 pair2221
    2221 pair_query2221.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1311 pair2221
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1311 pair2221
      23 46 56 65 0
      0 0 0 0
      pair_query1311.permutations pair_query2221.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1311 pair2221
        1311 2221 3 2 8 13 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1311 pair_query2221
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 56 65 46
        19 2 8 26 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1597 ordered_query4401
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 65 56 46
        16 1 8 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1606 ordered_query3798
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0349 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 56 65 23
        16 1 39 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3138 ordered_query4378
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1578 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 65 56 23
        19 2 23 19 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3147 ordered_query3775
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0663 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1312_0055 :
    rowColumnCheck integerGrams directData pair1312 55 = true := by
  apply row_decoded_column integerGrams directData pair1312 pair0055
    55 pair_query0055.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1312 pair0055
    23865452385123749400000000000 0 4
    (67398836537597635182308316120 + ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1312 pair0055
      23 47 0 55 67398836537597635182308316120
      (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110)
      pair_query1312.permutations pair_query0055.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1312 pair0055
        1312 55 51 2 1 0 14
        1 1 67398836537597635182308316120 67398836537597635182308316120
        _ _ IntegerQuarticData.holo2 pair_query1312 pair_query0055
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 0 55 47
        34 1 10 18 40
        1 1 (-39631453122590399246896669950) (-39631453122590399246896669950) IntegerQuarticData.mixed1
        ordered_query1541 ordered_query3732
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0418 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 55 0 47
        17 1 8 0 40
        1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1
        ordered_query1596 ordered_query0047
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0320 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 0 55 23
        17 1 10 18 40
        1 1 (-39631453122590399246896669950) (-39631453122590399246896669950) IntegerQuarticData.mixed1
        ordered_query3149 ordered_query3708
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0418 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 55 0 23
        34 1 8 0 40
        1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1
        ordered_query3204 ordered_query0023
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0320 (by decide +kernel))
  · exact scalar030_05

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1312_0992 :
    rowColumnCheck integerGrams directData pair1312 992 = true := by
  apply row_decoded_column integerGrams directData pair1312 pair0992
    992 pair_query0992.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1312 pair0992
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1312 pair0992
      23 47 16 56 0
      0 0 0 0
      pair_query1312.permutations pair_query0992.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1312 pair0992
        1312 992 51 2 1 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1312 pair_query0992
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 16 56 47
        32 1 20 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1557 ordered_query3799
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0818 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 56 16 47
        19 2 8 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1597 ordered_query1119
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 16 56 23
        19 2 10 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3165 ordered_query3775
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 56 16 23
        32 1 8 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3205 ordered_query1095
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0350 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1312_1312 :
    rowColumnCheck integerGrams directData pair1312 1312 = true := by
  apply row_decoded_column integerGrams directData pair1312 pair1312
    1312 pair_query1312.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1312 pair1312
    23865452385123749400000000000 16 4
    (59470379323669476077822786880 + (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1312 pair1312
      23 47 23 47 59470379323669476077822786880
      47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960
      pair_query1312.permutations pair_query1312.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1312 pair1312
        1312 1312 51 2 1 1 14
        1 1 59470379323669476077822786880 59470379323669476077822786880
        _ _ IntegerQuarticData.holo2 pair_query1312 pair_query1312
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 23 47 47
        0 0 23 47 67
        1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0
        ordered_query1564 ordered_query3196
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1588 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 47 23 47
        51 2 1 1 28
        1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2
        ordered_query1588 ordered_query1588
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 23 47 23
        51 2 10 10 28
        1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2
        ordered_query3172 ordered_query3172
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0290 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 47 23 23
        0 0 47 23 67
        1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0
        ordered_query3196 ordered_query1564
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3172 (by decide +kernel))
  · exact scalar030_07

theorem coefficient_1312_1356 :
    rowColumnCheck integerGrams directData pair1312 1356 = true := by
  apply row_decoded_column integerGrams directData pair1312 pair1356
    1356 pair_query1356.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1312 pair1356
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1312 pair1356
      23 47 24 48 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query1312.permutations pair_query1356.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1312 pair1356
        1312 1356 51 2 1 2 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query1312 pair_query1356
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 24 48 47
        8 1 5 18 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1565 ordered_query3263
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0218 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 48 24 47
        59 3 1 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1589 ordered_query1655
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 24 48 23
        59 3 7 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3173 ordered_query3239
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 48 24 23
        8 1 8 15 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3197 ordered_query1631
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0335 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_1312_1399 :
    rowColumnCheck integerGrams directData pair1312 1399 = true := by
  apply row_decoded_column integerGrams directData pair1312 pair1399
    1399 pair_query1399.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1312 pair1399
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1312 pair1399
      23 47 25 49 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query1312.permutations pair_query1399.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1312 pair1399
        1312 1399 51 2 1 3 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query1312 pair_query1399
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 25 49 47
        136 1 5 18 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1566 ordered_query3330
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0218 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 49 25 47
        187 3 1 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1590 ordered_query1722
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 25 49 23
        187 3 7 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3174 ordered_query3306
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 49 25 23
        136 1 8 15 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3198 ordered_query1698
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0335 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_1312_1441 :
    rowColumnCheck integerGrams directData pair1312 1441 = true := by
  apply row_decoded_column integerGrams directData pair1312 pair1441
    1441 pair_query1441.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1312 pair1441
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1312 pair1441
      23 47 26 50 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query1312.permutations pair_query1441.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1312 pair1441
        1312 1441 51 2 1 4 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query1312 pair_query1441
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 26 50 47
        128 1 5 18 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1567 ordered_query3397
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0218 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 50 26 47
        179 3 1 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1591 ordered_query1789
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 26 50 23
        179 3 7 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3175 ordered_query3373
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 50 26 23
        128 1 8 15 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3199 ordered_query1765
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0335 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_1312_1482 :
    rowColumnCheck integerGrams directData pair1312 1482 = true := by
  apply row_decoded_column integerGrams directData pair1312 pair1482
    1482 pair_query1482.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1312 pair1482
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1312 pair1482
      23 47 27 51 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query1312.permutations pair_query1482.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1312 pair1482
        1312 1482 51 2 1 5 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query1312 pair_query1482
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 27 51 47
        4 1 5 18 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1568 ordered_query3464
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0218 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 51 27 47
        55 3 1 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1592 ordered_query1856
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 27 51 23
        55 3 7 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3176 ordered_query3440
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 51 27 23
        4 1 8 15 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3200 ordered_query1832
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0335 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_1312_1522 :
    rowColumnCheck integerGrams directData pair1312 1522 = true := by
  apply row_decoded_column integerGrams directData pair1312 pair1522
    1522 pair_query1522.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1312 pair1522
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1312 pair1522
      23 47 28 52 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query1312.permutations pair_query1522.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1312 pair1522
        1312 1522 51 2 1 6 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query1312 pair_query1522
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 28 52 47
        68 1 5 18 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1569 ordered_query3531
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0218 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 52 28 47
        119 3 1 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1593 ordered_query1923
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 28 52 23
        119 3 7 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3177 ordered_query3507
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 52 28 23
        68 1 8 15 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3201 ordered_query1899
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0335 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_1312_1561 :
    rowColumnCheck integerGrams directData pair1312 1561 = true := by
  apply row_decoded_column integerGrams directData pair1312 pair1561
    1561 pair_query1561.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1312 pair1561
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1312 pair1561
      23 47 29 53 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query1312.permutations pair_query1561.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1312 pair1561
        1312 1561 51 2 1 7 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query1312 pair_query1561
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 29 53 47
        64 1 5 18 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1570 ordered_query3598
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0218 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 53 29 47
        115 3 1 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1594 ordered_query1990
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 29 53 23
        115 3 7 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3178 ordered_query3574
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 53 29 23
        64 1 8 15 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3202 ordered_query1966
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0335 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_1312_1599 :
    rowColumnCheck integerGrams directData pair1312 1599 = true := by
  apply row_decoded_column integerGrams directData pair1312 pair1599
    1599 pair_query1599.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1312 pair1599
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1312 pair1599
      23 47 30 54 0
      0 0 0 0
      pair_query1312.permutations pair_query1599.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1312 pair1599
        1312 1599 51 2 1 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1312 pair_query1599
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 30 54 47
        2 1 20 18 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1571 ordered_query3665
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0818 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 54 30 47
        49 2 8 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1595 ordered_query2057
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 30 54 23
        49 2 10 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3179 ordered_query3641
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 54 30 23
        2 1 8 30 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3203 ordered_query2033
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0350 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1312_1841 :
    rowColumnCheck integerGrams directData pair1312 1841 = true := by
  apply row_decoded_column integerGrams directData pair1312 pair1841
    1841 pair_query1841.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1312 pair1841
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1312 pair1841
      23 47 37 65 0
      0 0 0 0
      pair_query1312.permutations pair_query1841.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1312 pair1841
        1312 1841 51 2 1 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1312 pair_query1841
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 37 65 47
        35 2 1 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1578 ordered_query4402
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 65 37 47
        16 1 8 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1606 ordered_query2526
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0350 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 37 65 23
        16 1 20 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3186 ordered_query4378
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0818 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 65 37 23
        35 2 20 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3214 ordered_query2502
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0570 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1312_2024 :
    rowColumnCheck integerGrams directData pair1312 2024 = true := by
  apply row_decoded_column integerGrams directData pair1312 pair2024
    2024 pair_query2024.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1312 pair2024
    23865452385123749400000000000 0 4
    (48757056057902854962638029692 + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1312 pair2024
      23 47 44 66 48757056057902854962638029692
      (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423)
      pair_query1312.permutations pair_query2024.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1312 pair2024
        1312 2024 51 2 1 12 14
        1 1 48757056057902854962638029692 48757056057902854962638029692
        _ _ IntegerQuarticData.holo2 pair_query1312 pair_query2024
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 44 66 47
        33 2 8 25 28
        (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query1585 ordered_query4469
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 66 44 47
        18 2 8 25 28
        1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query1607 ordered_query2995
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 44 66 23
        18 2 20 19 28
        (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query3193 ordered_query4445
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0579 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 66 44 23
        33 2 20 19 28
        1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query3215 ordered_query2971
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0579 (by decide +kernel))
  · exact scalar056_12

theorem coefficient_1312_2037 :
    rowColumnCheck integerGrams directData pair1312 2037 = true := by
  apply row_decoded_column integerGrams directData pair1312 pair2037
    2037 pair_query2037.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1312 pair2037
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1312 pair2037
      23 47 45 57 0
      0 0 0 0
      pair_query1312.permutations pair_query2037.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1312 pair2037
        1312 2037 51 2 1 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1312 pair_query2037
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 45 57 47
        1 1 8 30 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1586 ordered_query3866
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0350 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 57 45 47
        50 2 1 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1598 ordered_query3062
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 45 57 23
        50 2 20 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3194 ordered_query3842
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0570 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 57 45 23
        1 1 20 18 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3206 ordered_query3038
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0818 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1312_2065 :
    rowColumnCheck integerGrams directData pair1312 2065 = true := by
  apply row_decoded_column integerGrams directData pair1312 pair2065
    2065 pair_query2065.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1312 pair2065
    23865452385123749400000000000 0 (-4)
    ((-48757056057902854962638029692) + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1312 pair2065
      23 47 46 64 (-48757056057902854962638029692)
      36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423
      pair_query1312.permutations pair_query2065.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1312 pair2065
        1312 2065 51 2 1 13 14
        1 1 (-48757056057902854962638029692) (-48757056057902854962638029692)
        _ _ IntegerQuarticData.holo2 pair_query1312 pair_query2065
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 46 64 47
        3 2 8 25 28
        1 1 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query1587 ordered_query4335
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 64 46 47
        48 2 8 25 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query1605 ordered_query3129
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 46 64 23
        48 2 20 19 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query3195 ordered_query4311
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0579 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 64 46 23
        3 2 20 19 28
        1 1 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query3213 ordered_query3105
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0579 (by decide +kernel))
  · exact scalar056_00

theorem coefficient_1313_0121 :
    rowColumnCheck integerGrams directData pair1313 121 = true := by
  apply row_decoded_column integerGrams directData pair1313 pair0121
    121 pair_query0121.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1313 pair0121
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1313 pair0121
      23 48 1 55 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query1313.permutations pair_query0121.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1313 pair0121
        1313 121 59 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1313 pair_query0121
        holo_map059 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 1 55 48
        42 2 10 15 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1542 ordered_query3733
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0295 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 55 1 48
        17 1 8 1 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1596 ordered_query0115
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0321 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 1 55 23
        17 1 11 18 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3217 ordered_query3708
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0458 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 55 1 23
        42 2 6 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3271 ordered_query0090
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0169 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_1313_1042 :
    rowColumnCheck integerGrams directData pair1313 1042 = true := by
  apply row_decoded_column integerGrams directData pair1313 pair1042
    1042 pair_query1042.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1313 pair1042
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1313 pair1042
      23 48 17 56 0
      0 0 0 0
      pair_query1313.permutations pair_query1042.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1313 pair1042
        1313 1042 59 3 1 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1313 pair_query1042
        holo_map059 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 17 56 48
        40 2 20 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1558 ordered_query3800
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0575 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 56 17 48
        19 2 8 2 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1597 ordered_query1187
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 17 56 23
        19 2 11 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3233 ordered_query3775
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0327 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 56 17 23
        40 2 6 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3272 ordered_query1162
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0193 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1313_1313 :
    rowColumnCheck integerGrams directData pair1313 1313 = true := by
  apply row_decoded_column integerGrams directData pair1313 pair1313
    1313 pair_query1313.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1313 pair1313
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1313 pair1313
      23 48 23 48 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query1313.permutations pair_query1313.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1313 pair1313
        1313 1313 59 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query1313 pair_query1313
        holo_map059 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 23 48 48
        0 0 23 48 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1564 ordered_query3264
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1589 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 48 23 48
        59 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query1589 ordered_query1589
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 23 48 23
        59 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query3239 ordered_query3239
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 48 23 23
        0 0 48 23 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3264 ordered_query1564
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3239 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_1313_1355 :
    rowColumnCheck integerGrams directData pair1313 1355 = true := by
  apply row_decoded_column integerGrams directData pair1313 pair1355
    1355 pair_query1355.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1313 pair1355
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1313 pair1355
      23 48 24 47 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query1313.permutations pair_query1355.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1313 pair1355
        1313 1355 59 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1313 pair_query1355
        holo_map059 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 24 47 48
        8 1 5 8 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1565 ordered_query3197
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0208 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 47 24 48
        51 2 1 2 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1588 ordered_query1656
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 24 47 23
        51 2 11 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3240 ordered_query3172
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 47 24 23
        8 1 18 15 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3263 ordered_query1631
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0735 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_1313_1400 :
    rowColumnCheck integerGrams directData pair1313 1400 = true := by
  apply row_decoded_column integerGrams directData pair1313 pair1400
    1400 pair_query1400.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1313 pair1400
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1313 pair1400
      23 48 25 50 0
      0 0 0 0
      pair_query1313.permutations pair_query1400.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1313 pair1400
        1313 1400 59 3 1 3 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1313 pair_query1400
        holo_map059 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 25 50 48
        136 1 5 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1566 ordered_query3398
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 50 25 48
        179 3 1 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1591 ordered_query1723
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 25 50 23
        179 3 10 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3241 ordered_query3373
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 50 25 23
        136 1 28 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3266 ordered_query1698
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1135 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1313_1440 :
    rowColumnCheck integerGrams directData pair1313 1440 = true := by
  apply row_decoded_column integerGrams directData pair1313 pair1440
    1440 pair_query1440.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1313 pair1440
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1313 pair1440
      23 48 26 49 0
      0 0 0 0
      pair_query1313.permutations pair_query1440.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1313 pair1440
        1313 1440 59 3 1 4 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1313 pair_query1440
        holo_map059 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 26 49 48
        128 1 5 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1567 ordered_query3331
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 49 26 48
        187 3 1 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1590 ordered_query1790
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 26 49 23
        187 3 9 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3242 ordered_query3306
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 49 26 23
        128 1 38 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3265 ordered_query1765
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1535 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1313_1635 :
    rowColumnCheck integerGrams directData pair1313 1635 = true := by
  apply row_decoded_column integerGrams directData pair1313 pair1635
    1635 pair_query1635.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1313 pair1635
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1313 pair1635
      23 48 31 54 0
      0 0 0 0
      pair_query1313.permutations pair_query1635.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1313 pair1635
        1313 1635 59 3 1 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1313 pair_query1635
        holo_map059 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 31 54 48
        10 2 20 15 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1572 ordered_query3666
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0575 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 54 31 48
        49 2 8 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1595 ordered_query2125
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 31 54 23
        49 2 11 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3247 ordered_query3641
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0327 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 54 31 23
        10 2 6 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3270 ordered_query2100
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0193 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1313_1870 :
    rowColumnCheck integerGrams directData pair1313 1870 = true := by
  apply row_decoded_column integerGrams directData pair1313 pair1870
    1870 pair_query1870.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1313 pair1870
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1313 pair1870
      23 48 38 65 0
      0 0 0 0
      pair_query1313.permutations pair_query1870.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1313 pair1870
        1313 1870 59 3 1 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1313 pair_query1870
        holo_map059 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 38 65 48
        43 3 1 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1579 ordered_query4403
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 65 38 48
        16 1 8 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1606 ordered_query2594
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0351 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 38 65 23
        16 1 21 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3254 ordered_query4378
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0858 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 65 38 23
        43 3 14 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3281 ordered_query2569
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1313_2038 :
    rowColumnCheck integerGrams directData pair1313 2038 = true := by
  apply row_decoded_column integerGrams directData pair1313 pair2038
    2038 pair_query2038.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1313 pair2038
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1313 pair2038
      23 48 45 58 0
      0 0 0 0
      pair_query1313.permutations pair_query2038.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1313 pair2038
        1313 2038 59 3 1 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1313 pair_query2038
        holo_map059 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 45 58 48
        1 1 8 31 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1586 ordered_query3934
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0351 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 58 45 48
        58 3 1 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1599 ordered_query3063
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 45 58 23
        58 3 14 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3261 ordered_query3909
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 58 45 23
        1 1 21 18 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3274 ordered_query3038
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0858 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1314_0186 :
    rowColumnCheck integerGrams directData pair1314 186 = true := by
  apply row_decoded_column integerGrams directData pair1314 pair0186
    186 pair_query0186.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1314 pair0186
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1314 pair0186
      23 49 2 55 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query1314.permutations pair_query0186.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1314 pair0186
        1314 186 187 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1314 pair_query0186
        holo_map187 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 2 55 49
        170 2 10 15 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1543 ordered_query3734
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0295 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 55 2 49
        17 1 8 2 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1596 ordered_query0183
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 2 55 23
        17 1 12 18 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3285 ordered_query3708
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0498 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 55 2 23
        170 2 6 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3338 ordered_query0157
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0169 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_1314_1091 :
    rowColumnCheck integerGrams directData pair1314 1091 = true := by
  apply row_decoded_column integerGrams directData pair1314 pair1091
    1091 pair_query1091.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1314 pair1091
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1314 pair1091
      23 49 18 56 0
      0 0 0 0
      pair_query1314.permutations pair_query1091.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1314 pair1091
        1314 1091 187 3 1 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1314 pair_query1091
        holo_map187 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 18 56 49
        168 2 20 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1559 ordered_query3801
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0575 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 56 18 49
        19 2 8 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1597 ordered_query1255
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 18 56 23
        19 2 12 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3301 ordered_query3775
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0355 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 56 18 23
        168 2 6 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3339 ordered_query1229
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0193 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1314_1314 :
    rowColumnCheck integerGrams directData pair1314 1314 = true := by
  apply row_decoded_column integerGrams directData pair1314 pair1314
    1314 pair_query1314.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1314 pair1314
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1314 pair1314
      23 49 23 49 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query1314.permutations pair_query1314.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1314 pair1314
        1314 1314 187 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query1314 pair_query1314
        holo_map187 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 23 49 49
        0 0 23 49 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1564 ordered_query3332
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1590 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 49 23 49
        187 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query1590 ordered_query1590
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 23 49 23
        187 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query3306 ordered_query3306
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 49 23 23
        0 0 49 23 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3332 ordered_query1564
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3306 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_1314_1358 :
    rowColumnCheck integerGrams directData pair1314 1358 = true := by
  apply row_decoded_column integerGrams directData pair1314 pair1358
    1358 pair_query1358.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1314 pair1358
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1314 pair1358
      23 49 24 50 0
      0 0 0 0
      pair_query1314.permutations pair_query1358.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1314 pair1358
        1314 1358 187 3 1 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1314 pair_query1358
        holo_map187 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 24 50 49
        8 1 5 38 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1565 ordered_query3399
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 50 24 49
        179 3 1 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1591 ordered_query1657
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 24 50 23
        179 3 9 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3307 ordered_query3373
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 50 24 23
        8 1 28 15 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3333 ordered_query1631
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1135 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1314_1397 :
    rowColumnCheck integerGrams directData pair1314 1397 = true := by
  apply row_decoded_column integerGrams directData pair1314 pair1397
    1397 pair_query1397.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1314 pair1397
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1314 pair1397
      23 49 25 47 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query1314.permutations pair_query1397.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1314 pair1397
        1314 1397 187 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1314 pair_query1397
        holo_map187 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 25 47 49
        136 1 5 8 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1566 ordered_query3198
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0208 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 47 25 49
        51 2 1 3 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1588 ordered_query1724
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 25 47 23
        51 2 12 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3308 ordered_query3172
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0346 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 47 25 23
        136 1 18 15 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3330 ordered_query1698
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0735 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_1314_1439 :
    rowColumnCheck integerGrams directData pair1314 1439 = true := by
  apply row_decoded_column integerGrams directData pair1314 pair1439
    1439 pair_query1439.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1314 pair1439
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1314 pair1439
      23 49 26 48 0
      0 0 0 0
      pair_query1314.permutations pair_query1439.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1314 pair1439
        1314 1439 187 3 1 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1314 pair_query1439
        holo_map187 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 26 48 49
        128 1 5 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1567 ordered_query3265
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 48 26 49
        59 3 1 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1589 ordered_query1791
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 26 48 23
        59 3 9 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3309 ordered_query3239
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 48 26 23
        128 1 28 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3331 ordered_query1765
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1135 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1314_1670 :
    rowColumnCheck integerGrams directData pair1314 1670 = true := by
  apply row_decoded_column integerGrams directData pair1314 pair1670
    1670 pair_query1670.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1314 pair1670
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1314 pair1670
      23 49 32 54 0
      0 0 0 0
      pair_query1314.permutations pair_query1670.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1314 pair1670
        1314 1670 187 3 1 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1314 pair_query1670
        holo_map187 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 32 54 49
        138 2 20 15 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1573 ordered_query3667
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0575 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 54 32 49
        49 2 8 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1595 ordered_query2193
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 32 54 23
        49 2 12 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3315 ordered_query3641
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0355 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 54 32 23
        138 2 6 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3337 ordered_query2167
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0193 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1314_1898 :
    rowColumnCheck integerGrams directData pair1314 1898 = true := by
  apply row_decoded_column integerGrams directData pair1314 pair1898
    1898 pair_query1898.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1314 pair1898
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1314 pair1898
      23 49 39 65 0
      0 0 0 0
      pair_query1314.permutations pair_query1898.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1314 pair1898
        1314 1898 187 3 1 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1314 pair_query1898
        holo_map187 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 39 65 49
        171 3 1 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1580 ordered_query4404
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 65 39 49
        16 1 8 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1606 ordered_query2662
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0352 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 39 65 23
        16 1 22 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3322 ordered_query4378
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0898 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 65 39 23
        171 3 14 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3348 ordered_query2636
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1314_2039 :
    rowColumnCheck integerGrams directData pair1314 2039 = true := by
  apply row_decoded_column integerGrams directData pair1314 pair2039
    2039 pair_query2039.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1314 pair2039
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1314 pair2039
      23 49 45 59 0
      0 0 0 0
      pair_query1314.permutations pair_query2039.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1314 pair2039
        1314 2039 187 3 1 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1314 pair_query2039
        holo_map187 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 45 59 49
        1 1 8 32 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1586 ordered_query4002
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0352 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 59 45 49
        186 3 1 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1600 ordered_query3064
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 45 59 23
        186 3 14 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3328 ordered_query3976
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 59 45 23
        1 1 22 18 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3342 ordered_query3038
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0898 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1315_0250 :
    rowColumnCheck integerGrams directData pair1315 250 = true := by
  apply row_decoded_column integerGrams directData pair1315 pair0250
    250 pair_query0250.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1315 pair0250
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1315 pair0250
      23 50 3 55 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query1315.permutations pair_query0250.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1315 pair0250
        1315 250 179 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1315 pair_query0250
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 3 55 50
        162 2 10 15 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1544 ordered_query3735
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0295 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 55 3 50
        17 1 8 3 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1596 ordered_query0251
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 3 55 23
        17 1 13 18 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3353 ordered_query3708
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0538 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 55 3 23
        162 2 6 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3405 ordered_query0224
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0169 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_1315_1139 :
    rowColumnCheck integerGrams directData pair1315 1139 = true := by
  apply row_decoded_column integerGrams directData pair1315 pair1139
    1139 pair_query1139.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1315 pair1139
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1315 pair1139
      23 50 19 56 0
      0 0 0 0
      pair_query1315.permutations pair_query1139.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1315 pair1139
        1315 1139 179 3 1 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1315 pair_query1139
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 19 56 50
        160 2 20 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1560 ordered_query3802
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0575 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 56 19 50
        19 2 8 4 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1597 ordered_query1323
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 19 56 23
        19 2 13 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3369 ordered_query3775
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0383 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 56 19 23
        160 2 6 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3406 ordered_query1296
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0193 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1315_1315 :
    rowColumnCheck integerGrams directData pair1315 1315 = true := by
  apply row_decoded_column integerGrams directData pair1315 pair1315
    1315 pair_query1315.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1315 pair1315
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1315 pair1315
      23 50 23 50 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query1315.permutations pair_query1315.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1315 pair1315
        1315 1315 179 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query1315 pair_query1315
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 23 50 50
        0 0 23 50 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1564 ordered_query3400
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1591 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 50 23 50
        179 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query1591 ordered_query1591
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 23 50 23
        179 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query3373 ordered_query3373
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 50 23 23
        0 0 50 23 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3400 ordered_query1564
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3373 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_1315_1357 :
    rowColumnCheck integerGrams directData pair1315 1357 = true := by
  apply row_decoded_column integerGrams directData pair1315 pair1357
    1357 pair_query1357.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1315 pair1357
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1315 pair1357
      23 50 24 49 0
      0 0 0 0
      pair_query1315.permutations pair_query1357.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1315 pair1357
        1315 1357 179 3 1 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1315 pair_query1357
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 24 49 50
        8 1 5 28 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1565 ordered_query3333
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 49 24 50
        187 3 1 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1590 ordered_query1658
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 24 49 23
        187 3 10 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3374 ordered_query3306
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 49 24 23
        8 1 38 15 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3399 ordered_query1631
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1535 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1315_1398 :
    rowColumnCheck integerGrams directData pair1315 1398 = true := by
  apply row_decoded_column integerGrams directData pair1315 pair1398
    1398 pair_query1398.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1315 pair1398
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1315 pair1398
      23 50 25 48 0
      0 0 0 0
      pair_query1315.permutations pair_query1398.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1315 pair1398
        1315 1398 179 3 1 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1315 pair_query1398
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 25 48 50
        136 1 5 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1566 ordered_query3266
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 48 25 50
        59 3 1 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1589 ordered_query1725
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 25 48 23
        59 3 10 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3375 ordered_query3239
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 48 25 23
        136 1 38 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3398 ordered_query1698
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1535 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1315_1438 :
    rowColumnCheck integerGrams directData pair1315 1438 = true := by
  apply row_decoded_column integerGrams directData pair1315 pair1438
    1438 pair_query1438.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1315 pair1438
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1315 pair1438
      23 50 26 47 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query1315.permutations pair_query1438.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1315 pair1438
        1315 1438 179 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1315 pair_query1438
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 26 47 50
        128 1 5 8 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1567 ordered_query3199
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0208 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 47 26 50
        51 2 1 4 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1588 ordered_query1792
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 26 47 23
        51 2 13 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3376 ordered_query3172
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0374 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 47 26 23
        128 1 18 15 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3397 ordered_query1765
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0735 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_1315_1704 :
    rowColumnCheck integerGrams directData pair1315 1704 = true := by
  apply row_decoded_column integerGrams directData pair1315 pair1704
    1704 pair_query1704.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1315 pair1704
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1315 pair1704
      23 50 33 54 0
      0 0 0 0
      pair_query1315.permutations pair_query1704.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1315 pair1704
        1315 1704 179 3 1 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1315 pair_query1704
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 33 54 50
        130 2 20 15 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1574 ordered_query3668
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0575 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 54 33 50
        49 2 8 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1595 ordered_query2261
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 33 54 23
        49 2 13 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3383 ordered_query3641
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0383 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 54 33 23
        130 2 6 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3404 ordered_query2234
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0193 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1315_1925 :
    rowColumnCheck integerGrams directData pair1315 1925 = true := by
  apply row_decoded_column integerGrams directData pair1315 pair1925
    1925 pair_query1925.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1315 pair1925
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1315 pair1925
      23 50 40 65 0
      0 0 0 0
      pair_query1315.permutations pair_query1925.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1315 pair1925
        1315 1925 179 3 1 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1315 pair_query1925
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 40 65 50
        163 3 1 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1581 ordered_query4405
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 65 40 50
        16 1 8 33 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1606 ordered_query2730
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0353 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 40 65 23
        16 1 23 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3390 ordered_query4378
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0938 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 65 40 23
        163 3 14 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3415 ordered_query2703
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1315_2040 :
    rowColumnCheck integerGrams directData pair1315 2040 = true := by
  apply row_decoded_column integerGrams directData pair1315 pair2040
    2040 pair_query2040.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1315 pair2040
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1315 pair2040
      23 50 45 60 0
      0 0 0 0
      pair_query1315.permutations pair_query2040.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1315 pair2040
        1315 2040 179 3 1 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1315 pair_query2040
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 45 60 50
        1 1 8 33 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1586 ordered_query4070
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0353 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 60 45 50
        178 3 1 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1601 ordered_query3065
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 45 60 23
        178 3 14 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3395 ordered_query4043
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 60 45 23
        1 1 23 18 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3410 ordered_query3038
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0938 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1316_0313 :
    rowColumnCheck integerGrams directData pair1316 313 = true := by
  apply row_decoded_column integerGrams directData pair1316 pair0313
    313 pair_query0313.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1316 pair0313
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1316 pair0313
      23 51 4 55 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query1316.permutations pair_query0313.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1316 pair0313
        1316 313 55 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1316 pair_query0313
        holo_map055 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 4 55 51
        38 2 10 15 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1545 ordered_query3736
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0295 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 55 4 51
        17 1 8 4 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1596 ordered_query0319
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0324 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 4 55 23
        17 1 14 18 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3421 ordered_query3708
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0578 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 55 4 23
        38 2 6 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3472 ordered_query0291
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0169 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_1316_1186 :
    rowColumnCheck integerGrams directData pair1316 1186 = true := by
  apply row_decoded_column integerGrams directData pair1316 pair1186
    1186 pair_query1186.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1316 pair1186
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1316 pair1186
      23 51 20 56 0
      0 0 0 0
      pair_query1316.permutations pair_query1186.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1316 pair1186
        1316 1186 55 3 1 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1316 pair_query1186
        holo_map055 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 20 56 51
        36 2 20 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1561 ordered_query3803
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0575 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 56 20 51
        19 2 8 5 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1597 ordered_query1391
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 20 56 23
        19 2 14 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3437 ordered_query3775
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0411 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 56 20 23
        36 2 6 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3473 ordered_query1363
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0193 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1316_1316 :
    rowColumnCheck integerGrams directData pair1316 1316 = true := by
  apply row_decoded_column integerGrams directData pair1316 pair1316
    1316 pair_query1316.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1316 pair1316
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1316 pair1316
      23 51 23 51 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query1316.permutations pair_query1316.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1316 pair1316
        1316 1316 55 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query1316 pair_query1316
        holo_map055 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 23 51 51
        0 0 23 51 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1564 ordered_query3468
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1592 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 51 23 51
        55 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query1592 ordered_query1592
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 23 51 23
        55 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query3440 ordered_query3440
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 51 23 23
        0 0 51 23 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3468 ordered_query1564
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3440 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_1316_1478 :
    rowColumnCheck integerGrams directData pair1316 1478 = true := by
  apply row_decoded_column integerGrams directData pair1316 pair1478
    1478 pair_query1478.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1316 pair1478
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1316 pair1478
      23 51 27 47 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query1316.permutations pair_query1478.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1316 pair1478
        1316 1478 55 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1316 pair_query1478
        holo_map055 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 27 47 51
        4 1 5 8 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1568 ordered_query3200
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0208 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 47 27 51
        51 2 1 5 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1588 ordered_query1860
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 27 47 23
        51 2 14 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3444 ordered_query3172
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0402 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 47 27 23
        4 1 18 15 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3464 ordered_query1832
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0735 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_1316_1523 :
    rowColumnCheck integerGrams directData pair1316 1523 = true := by
  apply row_decoded_column integerGrams directData pair1316 pair1523
    1523 pair_query1523.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1316 pair1523
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1316 pair1523
      23 51 28 53 0
      0 0 0 0
      pair_query1316.permutations pair_query1523.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1316 pair1523
        1316 1523 55 3 1 3 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1316 pair_query1523
        holo_map055 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 28 53 51
        68 1 5 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1569 ordered_query3602
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 53 28 51
        115 3 1 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1594 ordered_query1927
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 28 53 23
        115 3 10 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3445 ordered_query3574
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 53 28 23
        68 1 28 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3470 ordered_query1899
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1135 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1316_1560 :
    rowColumnCheck integerGrams directData pair1316 1560 = true := by
  apply row_decoded_column integerGrams directData pair1316 pair1560
    1560 pair_query1560.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1316 pair1560
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1316 pair1560
      23 51 29 52 0
      0 0 0 0
      pair_query1316.permutations pair_query1560.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1316 pair1560
        1316 1560 55 3 1 4 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1316 pair_query1560
        holo_map055 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 29 52 51
        64 1 5 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1570 ordered_query3535
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 52 29 51
        119 3 1 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1593 ordered_query1994
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 29 52 23
        119 3 9 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3446 ordered_query3507
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 52 29 23
        64 1 38 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3469 ordered_query1966
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1535 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1316_1737 :
    rowColumnCheck integerGrams directData pair1316 1737 = true := by
  apply row_decoded_column integerGrams directData pair1316 pair1737
    1737 pair_query1737.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1316 pair1737
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1316 pair1737
      23 51 34 54 0
      0 0 0 0
      pair_query1316.permutations pair_query1737.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1316 pair1737
        1316 1737 55 3 1 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1316 pair_query1737
        holo_map055 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 34 54 51
        6 2 20 15 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1575 ordered_query3669
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0575 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 54 34 51
        49 2 8 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1595 ordered_query2329
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 34 54 23
        49 2 14 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3451 ordered_query3641
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0411 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 54 34 23
        6 2 6 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3471 ordered_query2301
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0193 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1316_1951 :
    rowColumnCheck integerGrams directData pair1316 1951 = true := by
  apply row_decoded_column integerGrams directData pair1316 pair1951
    1951 pair_query1951.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1316 pair1951
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1316 pair1951
      23 51 41 65 0
      0 0 0 0
      pair_query1316.permutations pair_query1951.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1316 pair1951
        1316 1951 55 3 1 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1316 pair_query1951
        holo_map055 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 41 65 51
        39 3 1 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1582 ordered_query4406
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 65 41 51
        16 1 8 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1606 ordered_query2798
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0354 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 41 65 23
        16 1 24 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3458 ordered_query4378
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0978 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 65 41 23
        39 3 14 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3482 ordered_query2770
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1316_2041 :
    rowColumnCheck integerGrams directData pair1316 2041 = true := by
  apply row_decoded_column integerGrams directData pair1316 pair2041
    2041 pair_query2041.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1316 pair2041
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1316 pair2041
      23 51 45 61 0
      0 0 0 0
      pair_query1316.permutations pair_query2041.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1316 pair2041
        1316 2041 55 3 1 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1316 pair_query2041
        holo_map055 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 45 61 51
        1 1 8 34 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1586 ordered_query4138
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0354 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 61 45 51
        54 3 1 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1602 ordered_query3066
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 45 61 23
        54 3 14 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3462 ordered_query4110
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 61 45 23
        1 1 24 18 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3478 ordered_query3038
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0978 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1317_0555 :
    rowColumnCheck integerGrams directData pair1317 555 = true := by
  apply row_decoded_column integerGrams directData pair1317 pair0555
    555 pair_query0555.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1317 pair0555
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1317 pair0555
      23 52 8 55 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query1317.permutations pair_query0555.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1317 pair0555
        1317 555 119 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1317 pair_query0555
        holo_map119 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 8 55 52
        102 2 10 15 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1549 ordered_query3737
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0295 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 55 8 52
        17 1 8 5 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1596 ordered_query0588
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0325 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 8 55 23
        17 1 15 18 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3492 ordered_query3708
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0618 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 55 8 23
        102 2 6 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3539 ordered_query0559
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0169 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_1317_1232 :
    rowColumnCheck integerGrams directData pair1317 1232 = true := by
  apply row_decoded_column integerGrams directData pair1317 pair1232
    1232 pair_query1232.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1317 pair1232
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1317 pair1232
      23 52 21 56 0
      0 0 0 0
      pair_query1317.permutations pair_query1232.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1317 pair1232
        1317 1232 119 3 1 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1317 pair_query1232
        holo_map119 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 21 56 52
        100 2 20 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1562 ordered_query3804
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0575 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 56 21 52
        19 2 8 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1597 ordered_query1459
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 21 56 23
        19 2 15 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3505 ordered_query3775
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0439 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 56 21 23
        100 2 6 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3540 ordered_query1430
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0193 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1317_1317 :
    rowColumnCheck integerGrams directData pair1317 1317 = true := by
  apply row_decoded_column integerGrams directData pair1317 pair1317
    1317 pair_query1317.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1317 pair1317
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1317 pair1317
      23 52 23 52 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query1317.permutations pair_query1317.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1317 pair1317
        1317 1317 119 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query1317 pair_query1317
        holo_map119 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 23 52 52
        0 0 23 52 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1564 ordered_query3536
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1593 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 52 23 52
        119 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query1593 ordered_query1593
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 23 52 23
        119 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query3507 ordered_query3507
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 52 23 23
        0 0 52 23 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3536 ordered_query1564
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3507 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_1317_1484 :
    rowColumnCheck integerGrams directData pair1317 1484 = true := by
  apply row_decoded_column integerGrams directData pair1317 pair1484
    1484 pair_query1484.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1317 pair1484
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1317 pair1484
      23 52 27 53 0
      0 0 0 0
      pair_query1317.permutations pair_query1484.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1317 pair1484
        1317 1484 119 3 1 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1317 pair_query1484
        holo_map119 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 27 53 52
        4 1 5 38 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1568 ordered_query3603
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 53 27 52
        115 3 1 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1594 ordered_query1861
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 27 53 23
        115 3 9 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3511 ordered_query3574
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 53 27 23
        4 1 28 15 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3537 ordered_query1832
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1135 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1317_1517 :
    rowColumnCheck integerGrams directData pair1317 1517 = true := by
  apply row_decoded_column integerGrams directData pair1317 pair1517
    1517 pair_query1517.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1317 pair1517
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1317 pair1517
      23 52 28 47 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query1317.permutations pair_query1517.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1317 pair1517
        1317 1517 119 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1317 pair_query1517
        holo_map119 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 28 47 52
        68 1 5 8 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1569 ordered_query3201
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0208 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 47 28 52
        51 2 1 6 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1588 ordered_query1928
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 28 47 23
        51 2 15 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3512 ordered_query3172
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0430 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 47 28 23
        68 1 18 15 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3531 ordered_query1899
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0735 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_1317_1559 :
    rowColumnCheck integerGrams directData pair1317 1559 = true := by
  apply row_decoded_column integerGrams directData pair1317 pair1559
    1559 pair_query1559.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1317 pair1559
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1317 pair1559
      23 52 29 51 0
      0 0 0 0
      pair_query1317.permutations pair_query1559.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1317 pair1559
        1317 1559 119 3 1 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1317 pair_query1559
        holo_map119 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 29 51 52
        64 1 5 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1570 ordered_query3469
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 51 29 52
        55 3 1 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1592 ordered_query1995
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 29 51 23
        55 3 9 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3513 ordered_query3440
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 51 29 23
        64 1 28 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3535 ordered_query1966
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1135 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1317_1769 :
    rowColumnCheck integerGrams directData pair1317 1769 = true := by
  apply row_decoded_column integerGrams directData pair1317 pair1769
    1769 pair_query1769.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1317 pair1769
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1317 pair1769
      23 52 35 54 0
      0 0 0 0
      pair_query1317.permutations pair_query1769.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1317 pair1769
        1317 1769 119 3 1 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1317 pair_query1769
        holo_map119 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 35 54 52
        70 2 20 15 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1576 ordered_query3670
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0575 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 54 35 52
        49 2 8 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1595 ordered_query2397
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 35 54 23
        49 2 15 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3519 ordered_query3641
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0439 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 54 35 23
        70 2 6 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3538 ordered_query2368
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0193 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1317_1976 :
    rowColumnCheck integerGrams directData pair1317 1976 = true := by
  apply row_decoded_column integerGrams directData pair1317 pair1976
    1976 pair_query1976.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1317 pair1976
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1317 pair1976
      23 52 42 65 0
      0 0 0 0
      pair_query1317.permutations pair_query1976.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1317 pair1976
        1317 1976 119 3 1 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1317 pair_query1976
        holo_map119 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 42 65 52
        103 3 1 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1583 ordered_query4407
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 65 42 52
        16 1 8 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1606 ordered_query2866
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0355 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 42 65 23
        16 1 25 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3526 ordered_query4378
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 65 42 23
        103 3 14 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3549 ordered_query2837
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1317_2042 :
    rowColumnCheck integerGrams directData pair1317 2042 = true := by
  apply row_decoded_column integerGrams directData pair1317 pair2042
    2042 pair_query2042.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1317 pair2042
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1317 pair2042
      23 52 45 62 0
      0 0 0 0
      pair_query1317.permutations pair_query2042.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1317 pair2042
        1317 2042 119 3 1 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1317 pair_query2042
        holo_map119 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 45 62 52
        1 1 8 35 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1586 ordered_query4206
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0355 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 62 45 52
        118 3 1 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1603 ordered_query3067
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 45 62 23
        118 3 14 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3529 ordered_query4177
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 62 45 23
        1 1 25 18 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3546 ordered_query3038
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1018 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1318_0781 :
    rowColumnCheck integerGrams directData pair1318 781 = true := by
  apply row_decoded_column integerGrams directData pair1318 pair0781
    781 pair_query0781.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1318 pair0781
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1318 pair0781
      23 53 12 55 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query1318.permutations pair_query0781.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1318 pair0781
        1318 781 115 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1318 pair_query0781
        holo_map115 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 12 55 53
        98 2 10 15 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1553 ordered_query3738
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0295 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 55 12 53
        17 1 8 6 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1596 ordered_query0857
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0326 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 12 55 23
        17 1 16 18 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3563 ordered_query3708
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0658 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 55 12 23
        98 2 6 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3606 ordered_query0827
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0169 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_1318_1277 :
    rowColumnCheck integerGrams directData pair1318 1277 = true := by
  apply row_decoded_column integerGrams directData pair1318 pair1277
    1277 pair_query1277.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1318 pair1277
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1318 pair1277
      23 53 22 56 0
      0 0 0 0
      pair_query1318.permutations pair_query1277.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1318 pair1277
        1318 1277 115 3 1 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1318 pair_query1277
        holo_map115 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 22 56 53
        96 2 20 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1563 ordered_query3805
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0575 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 56 22 53
        19 2 8 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1597 ordered_query1527
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 22 56 23
        19 2 16 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3573 ordered_query3775
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0467 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 56 22 23
        96 2 6 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3607 ordered_query1497
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0193 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1318_1318 :
    rowColumnCheck integerGrams directData pair1318 1318 = true := by
  apply row_decoded_column integerGrams directData pair1318 pair1318
    1318 pair_query1318.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1318 pair1318
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1318 pair1318
      23 53 23 53 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query1318.permutations pair_query1318.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1318 pair1318
        1318 1318 115 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query1318 pair_query1318
        holo_map115 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 23 53 53
        0 0 23 53 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1564 ordered_query3604
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1594 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 53 23 53
        115 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query1594 ordered_query1594
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 23 53 23
        115 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query3574 ordered_query3574
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 53 23 23
        0 0 53 23 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3604 ordered_query1564
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3574 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_1318_1483 :
    rowColumnCheck integerGrams directData pair1318 1483 = true := by
  apply row_decoded_column integerGrams directData pair1318 pair1483
    1483 pair_query1483.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1318 pair1483
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1318 pair1483
      23 53 27 52 0
      0 0 0 0
      pair_query1318.permutations pair_query1483.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1318 pair1483
        1318 1483 115 3 1 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1318 pair_query1483
        holo_map115 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 27 52 53
        4 1 5 28 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1568 ordered_query3537
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 52 27 53
        119 3 1 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1593 ordered_query1862
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 27 52 23
        119 3 10 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3578 ordered_query3507
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 52 27 23
        4 1 38 15 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3603 ordered_query1832
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1535 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1318_1521 :
    rowColumnCheck integerGrams directData pair1318 1521 = true := by
  apply row_decoded_column integerGrams directData pair1318 pair1521
    1521 pair_query1521.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1318 pair1521
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1318 pair1521
      23 53 28 51 0
      0 0 0 0
      pair_query1318.permutations pair_query1521.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1318 pair1521
        1318 1521 115 3 1 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1318 pair_query1521
        holo_map115 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 28 51 53
        68 1 5 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1569 ordered_query3470
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 51 28 53
        55 3 1 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1592 ordered_query1929
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 28 51 23
        55 3 10 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3579 ordered_query3440
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 51 28 23
        68 1 38 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3602 ordered_query1899
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1535 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1318_1555 :
    rowColumnCheck integerGrams directData pair1318 1555 = true := by
  apply row_decoded_column integerGrams directData pair1318 pair1555
    1555 pair_query1555.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1318 pair1555
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1318 pair1555
      23 53 29 47 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query1318.permutations pair_query1555.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1318 pair1555
        1318 1555 115 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1318 pair_query1555
        holo_map115 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 29 47 53
        64 1 5 8 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1570 ordered_query3202
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0208 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 47 29 53
        51 2 1 7 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1588 ordered_query1996
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 29 47 23
        51 2 16 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3580 ordered_query3172
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0458 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 47 29 23
        64 1 18 15 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3598 ordered_query1966
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0735 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_1318_1800 :
    rowColumnCheck integerGrams directData pair1318 1800 = true := by
  apply row_decoded_column integerGrams directData pair1318 pair1800
    1800 pair_query1800.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1318 pair1800
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1318 pair1800
      23 53 36 54 0
      0 0 0 0
      pair_query1318.permutations pair_query1800.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1318 pair1800
        1318 1800 115 3 1 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1318 pair_query1800
        holo_map115 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 36 54 53
        66 2 20 15 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1577 ordered_query3671
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0575 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 54 36 53
        49 2 8 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1595 ordered_query2465
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 36 54 23
        49 2 16 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3587 ordered_query3641
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0467 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 54 36 23
        66 2 6 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3605 ordered_query2435
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0193 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1318_2000 :
    rowColumnCheck integerGrams directData pair1318 2000 = true := by
  apply row_decoded_column integerGrams directData pair1318 pair2000
    2000 pair_query2000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1318 pair2000
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1318 pair2000
      23 53 43 65 0
      0 0 0 0
      pair_query1318.permutations pair_query2000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1318 pair2000
        1318 2000 115 3 1 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1318 pair_query2000
        holo_map115 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 43 65 53
        99 3 1 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1584 ordered_query4408
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 65 43 53
        16 1 8 36 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1606 ordered_query2934
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0356 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 43 65 23
        16 1 26 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3594 ordered_query4378
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 65 43 23
        99 3 14 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3616 ordered_query2904
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1318_2043 :
    rowColumnCheck integerGrams directData pair1318 2043 = true := by
  apply row_decoded_column integerGrams directData pair1318 pair2043
    2043 pair_query2043.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1318 pair2043
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1318 pair2043
      23 53 45 63 0
      0 0 0 0
      pair_query1318.permutations pair_query2043.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1318 pair2043
        1318 2043 115 3 1 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1318 pair_query2043
        holo_map115 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 45 63 53
        1 1 8 36 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1586 ordered_query4274
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0356 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 63 45 53
        114 3 1 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1604 ordered_query3068
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 45 63 23
        114 3 14 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3596 ordered_query4244
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 63 45 23
        1 1 26 18 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3614 ordered_query3038
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1058 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1319_0056 :
    rowColumnCheck integerGrams directData pair1319 56 = true := by
  apply row_decoded_column integerGrams directData pair1319 pair0056
    56 pair_query0056.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1319 pair0056
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1319 pair0056
      23 54 0 56 0
      0 0 0 0
      pair_query1319.permutations pair_query0056.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1319 pair0056
        1319 56 49 2 8 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1319 pair_query0056
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 0 56 54
        34 1 10 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1541 ordered_query3806
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0438 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 56 0 54
        19 2 8 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1597 ordered_query0054
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 0 56 23
        19 2 17 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3618 ordered_query3775
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0495 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 56 0 23
        34 1 28 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3674 ordered_query0023
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1120 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1319_0991 :
    rowColumnCheck integerGrams directData pair1319 991 = true := by
  apply row_decoded_column integerGrams directData pair1319 pair0991
    991 pair_query0991.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1319 pair0991
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1319 pair0991
      23 54 16 55 (-184442809528552495319483134050)
      (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325)
      pair_query1319.permutations pair_query0991.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1319 pair0991
        1319 991 49 2 8 9 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query1319 pair_query0991
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 16 55 54
        32 1 20 28 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query1557 ordered_query3739
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0828 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 55 16 54
        17 1 8 7 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query1596 ordered_query1126
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0327 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 16 55 23
        17 1 17 18 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query3634 ordered_query3708
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0698 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 55 16 23
        32 1 38 30 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query3673 ordered_query1095
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1550 (by decide +kernel))
  · exact scalar030_02

theorem coefficient_1319_1319 :
    rowColumnCheck integerGrams directData pair1319 1319 = true := by
  apply row_decoded_column integerGrams directData pair1319 pair1319
    1319 pair_query1319.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1319 pair1319
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1319 pair1319
      23 54 23 54 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query1319.permutations pair_query1319.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1319 pair1319
        1319 1319 49 2 8 8 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query1319 pair_query1319
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0120 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 23 54 54
        0 0 23 54 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query1564 ordered_query3672
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1595 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 54 23 54
        49 2 8 8 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query1595 ordered_query1595
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 23 54 23
        49 2 19 19 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query3641 ordered_query3641
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0551 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 54 23 23
        0 0 54 23 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query3672 ordered_query1564
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3641 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_1319_1592 :
    rowColumnCheck integerGrams directData pair1319 1592 = true := by
  apply row_decoded_column integerGrams directData pair1319 pair1592
    1592 pair_query1592.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1319 pair1592
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1319 pair1592
      23 54 30 47 0
      0 0 0 0
      pair_query1319.permutations pair_query1592.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1319 pair1592
        1319 1592 49 2 8 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1319 pair_query1592
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 30 47 54
        2 1 20 8 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1571 ordered_query3203
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0808 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 47 30 54
        51 2 1 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1588 ordered_query2064
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 30 47 23
        51 2 18 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3648 ordered_query3172
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0514 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 47 30 23
        2 1 18 30 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3665 ordered_query2033
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0750 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1319_1629 :
    rowColumnCheck integerGrams directData pair1319 1629 = true := by
  apply row_decoded_column integerGrams directData pair1319 pair1629
    1629 pair_query1629.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1319 pair1629
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1319 pair1629
      23 54 31 48 0
      0 0 0 0
      pair_query1319.permutations pair_query1629.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1319 pair1629
        1319 1629 49 2 8 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1319 pair_query1629
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 31 48 54
        10 2 20 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1572 ordered_query3270
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0566 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 48 31 54
        59 3 1 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1589 ordered_query2131
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 31 48 23
        59 3 12 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3649 ordered_query3239
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 48 31 23
        10 2 15 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3666 ordered_query2100
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0445 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1319_1665 :
    rowColumnCheck integerGrams directData pair1319 1665 = true := by
  apply row_decoded_column integerGrams directData pair1319 pair1665
    1665 pair_query1665.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1319 pair1665
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1319 pair1665
      23 54 32 49 0
      0 0 0 0
      pair_query1319.permutations pair_query1665.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1319 pair1665
        1319 1665 49 2 8 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1319 pair_query1665
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 32 49 54
        138 2 20 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1573 ordered_query3337
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0566 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 49 32 54
        187 3 1 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1590 ordered_query2198
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 32 49 23
        187 3 12 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3650 ordered_query3306
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 49 32 23
        138 2 15 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3667 ordered_query2167
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0445 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1319_1700 :
    rowColumnCheck integerGrams directData pair1319 1700 = true := by
  apply row_decoded_column integerGrams directData pair1319 pair1700
    1700 pair_query1700.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1319 pair1700
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1319 pair1700
      23 54 33 50 0
      0 0 0 0
      pair_query1319.permutations pair_query1700.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1319 pair1700
        1319 1700 49 2 8 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1319 pair_query1700
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 33 50 54
        130 2 20 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1574 ordered_query3404
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0566 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 50 33 54
        179 3 1 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1591 ordered_query2265
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 33 50 23
        179 3 12 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3651 ordered_query3373
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 50 33 23
        130 2 15 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3668 ordered_query2234
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0445 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1319_1734 :
    rowColumnCheck integerGrams directData pair1319 1734 = true := by
  apply row_decoded_column integerGrams directData pair1319 pair1734
    1734 pair_query1734.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1319 pair1734
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1319 pair1734
      23 54 34 51 0
      0 0 0 0
      pair_query1319.permutations pair_query1734.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1319 pair1734
        1319 1734 49 2 8 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1319 pair_query1734
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 34 51 54
        6 2 20 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1575 ordered_query3471
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0566 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 51 34 54
        55 3 1 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1592 ordered_query2332
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 34 51 23
        55 3 12 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3652 ordered_query3440
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 51 34 23
        6 2 15 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3669 ordered_query2301
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0445 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1319_1767 :
    rowColumnCheck integerGrams directData pair1319 1767 = true := by
  apply row_decoded_column integerGrams directData pair1319 pair1767
    1767 pair_query1767.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1319 pair1767
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1319 pair1767
      23 54 35 52 0
      0 0 0 0
      pair_query1319.permutations pair_query1767.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1319 pair1767
        1319 1767 49 2 8 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1319 pair_query1767
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 35 52 54
        70 2 20 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1576 ordered_query3538
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0566 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 52 35 54
        119 3 1 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1593 ordered_query2399
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 35 52 23
        119 3 12 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3653 ordered_query3507
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 52 35 23
        70 2 15 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3670 ordered_query2368
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0445 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1319_1799 :
    rowColumnCheck integerGrams directData pair1319 1799 = true := by
  apply row_decoded_column integerGrams directData pair1319 pair1799
    1799 pair_query1799.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1319 pair1799
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1319 pair1799
      23 54 36 53 0
      0 0 0 0
      pair_query1319.permutations pair_query1799.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1319 pair1799
        1319 1799 49 2 8 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1319 pair_query1799
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 36 53 54
        66 2 20 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1577 ordered_query3605
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0566 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 53 36 54
        115 3 1 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1594 ordered_query2466
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 36 53 23
        115 3 12 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3654 ordered_query3574
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 53 36 23
        66 2 15 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3671 ordered_query2435
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0445 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1319_1842 :
    rowColumnCheck integerGrams directData pair1319 1842 = true := by
  apply row_decoded_column integerGrams directData pair1319 pair1842
    1842 pair_query1842.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1319 pair1842
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1319 pair1842
      23 54 37 66 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query1319.permutations pair_query1842.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1319 pair1842
        1319 1842 49 2 8 10 14
        (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query1319 pair_query1842
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0122 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 37 66 54
        35 2 1 27 28
        1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query1578 ordered_query4476
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 66 37 54
        18 2 8 24 28
        1 (-1) (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query1607 ordered_query2533
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 37 66 23
        18 2 21 19 28
        (-1) 1 (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query3655 ordered_query4445
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0607 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 66 37 23
        35 2 22 10 28
        (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query3684 ordered_query2502
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0626 (by decide +kernel))
  · exact scalar047_01

theorem coefficient_1319_2023 :
    rowColumnCheck integerGrams directData pair1319 2023 = true := by
  apply row_decoded_column integerGrams directData pair1319 pair2023
    2023 pair_query2023.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1319 pair2023
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1319 pair2023
      23 54 44 65 0
      0 0 0 0
      pair_query1319.permutations pair_query2023.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1319 pair2023
        1319 2023 49 2 8 13 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1319 pair_query2023
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 44 65 54
        33 2 8 26 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1585 ordered_query4409
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 65 44 54
        16 1 8 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1606 ordered_query3002
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0357 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 44 65 23
        16 1 27 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3662 ordered_query4378
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 65 44 23
        33 2 23 19 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3683 ordered_query2971
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0663 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1319_2044 :
    rowColumnCheck integerGrams directData pair1319 2044 = true := by
  apply row_decoded_column integerGrams directData pair1319 pair2044
    2044 pair_query2044.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1319 pair2044
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1319 pair2044
      23 54 45 64 0
      0 0 0 0
      pair_query1319.permutations pair_query2044.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1319 pair2044
        1319 2044 49 2 8 12 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1319 pair_query2044
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 45 64 54
        1 1 8 37 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1586 ordered_query4342
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0357 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 64 45 54
        48 2 8 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1605 ordered_query3069
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 45 64 23
        48 2 23 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3663 ordered_query4311
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0663 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 64 45 23
        1 1 27 18 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3682 ordered_query3038
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1098 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1319_2058 :
    rowColumnCheck integerGrams directData pair1319 2058 = true := by
  apply row_decoded_column integerGrams directData pair1319 pair2058
    2058 pair_query2058.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1319 pair2058
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1319 pair2058
      23 54 46 57 181455657647865285794310501300
      (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675)
      pair_query1319.permutations pair_query2058.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1319 pair2058
        1319 2058 49 2 8 11 14
        (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query1319 pair_query2058
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 46 57 54
        3 2 8 24 28
        1 1 (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query1587 ordered_query3873
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 57 46 54
        50 2 1 27 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query1598 ordered_query3136
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 46 57 23
        50 2 22 10 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query3664 ordered_query3842
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0626 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 57 46 23
        3 2 21 19 28
        1 1 (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query3675 ordered_query3105
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0607 (by decide +kernel))
  · exact scalar030_00

theorem coefficient_1320_0047 :
    rowColumnCheck integerGrams directData pair1320 47 = true := by
  apply row_decoded_column integerGrams directData pair1320 pair0047
    47 pair_query0047.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1320 pair0047
    23865452385123749400000000000 0 4
    ((-4375064988034342296894599400) + ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1320 pair0047
      23 55 0 47 (-4375064988034342296894599400)
      (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670)
      pair_query1320.permutations pair_query0047.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1320 pair0047
        1320 47 17 1 8 0 20
        1 1 (-4375064988034342296894599400) (-4375064988034342296894599400)
        _ _ IntegerQuarticData.holo1 pair_query1320 pair_query0047
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 0 47 55
        34 1 10 8 40
        1 1 (-35964312992178502628690843850) (-35964312992178502628690843850) IntegerQuarticData.mixed1
        ordered_query1541 ordered_query3204
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0408 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 47 0 55
        51 2 1 0 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query1588 ordered_query0055
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 0 47 23
        51 2 17 10 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query3685 ordered_query3172
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0486 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 47 0 23
        34 1 18 0 40
        1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1
        ordered_query3732 ordered_query0023
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0720 (by decide +kernel))
  · exact scalar057_05

theorem coefficient_1320_0114 :
    rowColumnCheck integerGrams directData pair1320 114 = true := by
  apply row_decoded_column integerGrams directData pair1320 pair0114
    114 pair_query0114.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1320 pair0114
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1320 pair0114
      23 55 1 48 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1320.permutations pair_query0114.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1320 pair0114
        1320 114 17 1 8 1 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1320 pair_query0114
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 1 48 55
        42 2 10 6 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1542 ordered_query3271
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0286 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 48 1 55
        59 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query1589 ordered_query0122
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 1 48 23
        59 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3686 ordered_query3239
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 48 1 23
        42 2 15 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3733 ordered_query0090
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0421 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1320_0180 :
    rowColumnCheck integerGrams directData pair1320 180 = true := by
  apply row_decoded_column integerGrams directData pair1320 pair0180
    180 pair_query0180.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1320 pair0180
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1320 pair0180
      23 55 2 49 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1320.permutations pair_query0180.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1320 pair0180
        1320 180 17 1 8 2 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1320 pair_query0180
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 2 49 55
        170 2 10 6 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1543 ordered_query3338
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0286 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 49 2 55
        187 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query1590 ordered_query0189
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 2 49 23
        187 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3687 ordered_query3306
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 49 2 23
        170 2 15 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3734 ordered_query0157
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0421 (by decide +kernel))
  · exact scalar057_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1320_0245 :
    rowColumnCheck integerGrams directData pair1320 245 = true := by
  apply row_decoded_column integerGrams directData pair1320 pair0245
    245 pair_query0245.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1320 pair0245
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1320 pair0245
      23 55 3 50 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1320.permutations pair_query0245.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1320 pair0245
        1320 245 17 1 8 3 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1320 pair_query0245
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 3 50 55
        162 2 10 6 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1544 ordered_query3405
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0286 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 50 3 55
        179 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query1591 ordered_query0256
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 3 50 23
        179 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3688 ordered_query3373
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 50 3 23
        162 2 15 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3735 ordered_query0224
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0421 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1320_0309 :
    rowColumnCheck integerGrams directData pair1320 309 = true := by
  apply row_decoded_column integerGrams directData pair1320 pair0309
    309 pair_query0309.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1320 pair0309
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1320 pair0309
      23 55 4 51 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1320.permutations pair_query0309.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1320 pair0309
        1320 309 17 1 8 4 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1320 pair_query0309
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 4 51 55
        38 2 10 6 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1545 ordered_query3472
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0286 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 51 4 55
        55 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query1592 ordered_query0323
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 4 51 23
        55 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3689 ordered_query3440
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 51 4 23
        38 2 15 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3736 ordered_query0291
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0421 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1320_0552 :
    rowColumnCheck integerGrams directData pair1320 552 = true := by
  apply row_decoded_column integerGrams directData pair1320 pair0552
    552 pair_query0552.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1320 pair0552
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1320 pair0552
      23 55 8 52 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1320.permutations pair_query0552.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1320 pair0552
        1320 552 17 1 8 5 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1320 pair_query0552
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 8 52 55
        102 2 10 6 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1549 ordered_query3539
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0286 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 52 8 55
        119 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query1593 ordered_query0591
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 8 52 23
        119 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3693 ordered_query3507
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 52 8 23
        102 2 15 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3737 ordered_query0559
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0421 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1320_0779 :
    rowColumnCheck integerGrams directData pair1320 779 = true := by
  apply row_decoded_column integerGrams directData pair1320 pair0779
    779 pair_query0779.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1320 pair0779
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1320 pair0779
      23 55 12 53 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1320.permutations pair_query0779.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1320 pair0779
        1320 779 17 1 8 6 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1320 pair_query0779
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 12 53 55
        98 2 10 6 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1553 ordered_query3606
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0286 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 53 12 55
        115 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query1594 ordered_query0859
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 12 53 23
        115 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3697 ordered_query3574
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 53 12 23
        98 2 15 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3738 ordered_query0827
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0421 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1320_0990 :
    rowColumnCheck integerGrams directData pair1320 990 = true := by
  apply row_decoded_column integerGrams directData pair1320 pair0990
    990 pair_query0990.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1320 pair0990
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1320 pair0990
      23 55 16 54 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query1320.permutations pair_query0990.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1320 pair0990
        1320 990 17 1 8 7 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query1320 pair_query0990
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 16 54 55
        32 1 20 38 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query1557 ordered_query3673
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0838 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 54 16 55
        49 2 8 9 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query1595 ordered_query1127
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 16 54 23
        49 2 18 19 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query3701 ordered_query3641
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0523 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 54 16 23
        32 1 28 30 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query3739 ordered_query1095
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1150 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_1320_1320 :
    rowColumnCheck integerGrams directData pair1320 1320 = true := by
  apply row_decoded_column integerGrams directData pair1320 pair1320
    1320 pair_query1320.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1320 pair1320
    23865452385123749400000000000 16 4
    (216693743492077617554804555540 + ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1320 pair1320
      23 55 23 55 216693743492077617554804555540
      (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520)
      pair_query1320.permutations pair_query1320.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1320 pair1320
        1320 1320 17 1 8 8 20
        1 1 216693743492077617554804555540 216693743492077617554804555540
        _ _ IntegerQuarticData.holo1 pair_query1320 pair_query1320
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 23 55 55
        0 0 23 55 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query1564 ordered_query3740
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1596 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 55 23 55
        17 1 8 8 40
        1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1
        ordered_query1596 ordered_query1596
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0328 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 23 55 23
        17 1 18 18 40
        1 1 61196694236783576917137692000 61196694236783576917137692000 IntegerQuarticData.mixed1
        ordered_query3708 ordered_query3708
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0738 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 55 23 23
        0 0 55 23 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query3740 ordered_query1564
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3708 (by decide +kernel))
  · exact scalar057_06

theorem coefficient_1320_1601 :
    rowColumnCheck integerGrams directData pair1320 1601 = true := by
  apply row_decoded_column integerGrams directData pair1320 pair1601
    1601 pair_query1601.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1320 pair1601
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1320 pair1601
      23 55 30 56 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query1320.permutations pair_query1601.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1320 pair1601
        1320 1601 17 1 8 9 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query1320 pair_query1601
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 30 56 55
        2 1 20 38 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query1571 ordered_query3807
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0838 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 56 30 55
        19 2 8 9 28
        1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query1597 ordered_query2065
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 30 56 23
        19 2 18 19 28
        1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query3715 ordered_query3775
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0523 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 56 30 23
        2 1 28 30 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query3741 ordered_query2033
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1150 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_1320_1833 :
    rowColumnCheck integerGrams directData pair1320 1833 = true := by
  apply row_decoded_column integerGrams directData pair1320 pair1833
    1833 pair_query1833.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1320 pair1833
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1320 pair1833
      23 55 37 57 0
      0 0 0 0
      pair_query1320.permutations pair_query1833.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1320 pair1833
        1320 1833 17 1 8 10 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1320 pair_query1833
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 37 57 55
        35 2 1 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1578 ordered_query3874
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 57 37 55
        50 2 1 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1598 ordered_query2534
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 37 57 23
        50 2 21 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3722 ordered_query3842
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0598 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 57 37 23
        35 2 21 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3742 ordered_query2502
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0598 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1320_1863 :
    rowColumnCheck integerGrams directData pair1320 1863 = true := by
  apply row_decoded_column integerGrams directData pair1320 pair1863
    1863 pair_query1863.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1320 pair1863
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1320 pair1863
      23 55 38 58 0
      0 0 0 0
      pair_query1320.permutations pair_query1863.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1320 pair1863
        1320 1863 17 1 8 11 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1320 pair_query1863
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 38 58 55
        43 3 1 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1579 ordered_query3941
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 58 38 55
        58 3 1 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1599 ordered_query2601
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 38 58 23
        58 3 15 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3723 ordered_query3909
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 58 38 23
        43 3 15 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3743 ordered_query2569
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1320_1892 :
    rowColumnCheck integerGrams directData pair1320 1892 = true := by
  apply row_decoded_column integerGrams directData pair1320 pair1892
    1892 pair_query1892.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1320 pair1892
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1320 pair1892
      23 55 39 59 0
      0 0 0 0
      pair_query1320.permutations pair_query1892.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1320 pair1892
        1320 1892 17 1 8 12 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1320 pair_query1892
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 39 59 55
        171 3 1 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1580 ordered_query4008
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 59 39 55
        186 3 1 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1600 ordered_query2668
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 39 59 23
        186 3 15 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3724 ordered_query3976
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 59 39 23
        171 3 15 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3744 ordered_query2636
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1320_1920 :
    rowColumnCheck integerGrams directData pair1320 1920 = true := by
  apply row_decoded_column integerGrams directData pair1320 pair1920
    1920 pair_query1920.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1320 pair1920
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1320 pair1920
      23 55 40 60 0
      0 0 0 0
      pair_query1320.permutations pair_query1920.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1320 pair1920
        1320 1920 17 1 8 13 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1320 pair_query1920
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 40 60 55
        163 3 1 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1581 ordered_query4075
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 60 40 55
        178 3 1 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1601 ordered_query2735
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 40 60 23
        178 3 15 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3725 ordered_query4043
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 60 40 23
        163 3 15 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3745 ordered_query2703
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1320_1947 :
    rowColumnCheck integerGrams directData pair1320 1947 = true := by
  apply row_decoded_column integerGrams directData pair1320 pair1947
    1947 pair_query1947.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1320 pair1947
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1320 pair1947
      23 55 41 61 0
      0 0 0 0
      pair_query1320.permutations pair_query1947.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1320 pair1947
        1320 1947 17 1 8 14 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1320 pair_query1947
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 41 61 55
        39 3 1 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1582 ordered_query4142
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 61 41 55
        54 3 1 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1602 ordered_query2802
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 41 61 23
        54 3 15 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3726 ordered_query4110
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 61 41 23
        39 3 15 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3746 ordered_query2770
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1320_1973 :
    rowColumnCheck integerGrams directData pair1320 1973 = true := by
  apply row_decoded_column integerGrams directData pair1320 pair1973
    1973 pair_query1973.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1320 pair1973
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1320 pair1973
      23 55 42 62 0
      0 0 0 0
      pair_query1320.permutations pair_query1973.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1320 pair1973
        1320 1973 17 1 8 15 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1320 pair_query1973
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 42 62 55
        103 3 1 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1583 ordered_query4209
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 62 42 55
        118 3 1 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1603 ordered_query2869
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 42 62 23
        118 3 15 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3727 ordered_query4177
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 62 42 23
        103 3 15 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3747 ordered_query2837
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1320_1998 :
    rowColumnCheck integerGrams directData pair1320 1998 = true := by
  apply row_decoded_column integerGrams directData pair1320 pair1998
    1998 pair_query1998.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1320 pair1998
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1320 pair1998
      23 55 43 63 0
      0 0 0 0
      pair_query1320.permutations pair_query1998.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1320 pair1998
        1320 1998 17 1 8 16 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1320 pair_query1998
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 43 63 55
        99 3 1 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1584 ordered_query4276
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 63 43 55
        114 3 1 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1604 ordered_query2936
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 43 63 23
        114 3 15 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3728 ordered_query4244
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 63 43 23
        99 3 15 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3748 ordered_query2904
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1320_2022 :
    rowColumnCheck integerGrams directData pair1320 2022 = true := by
  apply row_decoded_column integerGrams directData pair1320 pair2022
    2022 pair_query2022.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1320 pair2022
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1320 pair2022
      23 55 44 64 0
      0 0 0 0
      pair_query1320.permutations pair_query2022.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1320 pair2022
        1320 2022 17 1 8 17 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1320 pair_query2022
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 44 64 55
        33 2 8 27 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1585 ordered_query4343
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 64 44 55
        48 2 8 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1605 ordered_query3003
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 44 64 23
        48 2 22 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3729 ordered_query4311
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0635 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 64 44 23
        33 2 22 19 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3749 ordered_query2971
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0635 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1320_2045 :
    rowColumnCheck integerGrams directData pair1320 2045 = true := by
  apply row_decoded_column integerGrams directData pair1320 pair2045
    2045 pair_query2045.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1320 pair2045
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1320 pair2045
      23 55 45 65 0
      0 0 0 0
      pair_query1320.permutations pair_query2045.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1320 pair2045
        1320 2045 17 1 8 18 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1320 pair_query2045
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 45 65 55
        1 1 8 38 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1586 ordered_query4410
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0358 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 65 45 55
        16 1 8 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1606 ordered_query3070
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0358 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 45 65 23
        16 1 28 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3730 ordered_query4378
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 65 45 23
        1 1 28 18 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3750 ordered_query3038
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1138 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1320_2067 :
    rowColumnCheck integerGrams directData pair1320 2067 = true := by
  apply row_decoded_column integerGrams directData pair1320 pair2067
    2067 pair_query2067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1320 pair2067
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1320 pair2067
      23 55 46 66 0
      0 0 0 0
      pair_query1320.permutations pair_query2067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1320 pair2067
        1320 2067 17 1 8 19 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1320 pair_query2067
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 46 66 55
        3 2 8 27 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1587 ordered_query4477
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 66 46 55
        18 2 8 27 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1607 ordered_query3137
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 46 66 23
        18 2 22 19 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3731 ordered_query4445
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0635 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 66 46 23
        3 2 22 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3751 ordered_query3105
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0635 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1321_0054 :
    rowColumnCheck integerGrams directData pair1321 54 = true := by
  apply row_decoded_column integerGrams directData pair1321 pair0054
    54 pair_query0054.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1321 pair0054
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1321 pair0054
      23 56 0 54 0
      0 0 0 0
      pair_query1321.permutations pair_query0054.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1321 pair0054
        1321 54 19 2 8 0 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1321 pair_query0054
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 0 54 56
        34 1 10 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1541 ordered_query3674
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0428 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 54 0 56
        49 2 8 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1595 ordered_query0056
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 0 54 23
        49 2 17 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3752 ordered_query3641
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0495 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 54 0 23
        34 1 38 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3806 ordered_query0023
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1520 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1321_0983 :
    rowColumnCheck integerGrams directData pair1321 983 = true := by
  apply row_decoded_column integerGrams directData pair1321 pair0983
    983 pair_query0983.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1321 pair0983
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1321 pair0983
      23 56 16 47 0
      0 0 0 0
      pair_query1321.permutations pair_query0983.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1321 pair0983
        1321 983 19 2 8 1 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1321 pair_query0983
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 16 47 56
        32 1 20 8 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1557 ordered_query3205
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0808 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 47 16 56
        51 2 1 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1588 ordered_query1128
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 16 47 23
        51 2 19 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3768 ordered_query3172
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0542 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 47 16 23
        32 1 18 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3799 ordered_query1095
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0750 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1321_1034 :
    rowColumnCheck integerGrams directData pair1321 1034 = true := by
  apply row_decoded_column integerGrams directData pair1321 pair1034
    1034 pair_query1034.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1321 pair1034
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1321 pair1034
      23 56 17 48 0
      0 0 0 0
      pair_query1321.permutations pair_query1034.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1321 pair1034
        1321 1034 19 2 8 2 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1321 pair_query1034
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 17 48 56
        40 2 20 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1558 ordered_query3272
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0566 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 48 17 56
        59 3 1 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1589 ordered_query1195
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 17 48 23
        59 3 13 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3769 ordered_query3239
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 48 17 23
        40 2 15 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3800 ordered_query1162
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0445 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1321_1084 :
    rowColumnCheck integerGrams directData pair1321 1084 = true := by
  apply row_decoded_column integerGrams directData pair1321 pair1084
    1084 pair_query1084.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1321 pair1084
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1321 pair1084
      23 56 18 49 0
      0 0 0 0
      pair_query1321.permutations pair_query1084.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1321 pair1084
        1321 1084 19 2 8 3 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1321 pair_query1084
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 18 49 56
        168 2 20 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1559 ordered_query3339
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0566 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 49 18 56
        187 3 1 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1590 ordered_query1262
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 18 49 23
        187 3 13 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3770 ordered_query3306
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 49 18 23
        168 2 15 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3801 ordered_query1229
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0445 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1321_1133 :
    rowColumnCheck integerGrams directData pair1321 1133 = true := by
  apply row_decoded_column integerGrams directData pair1321 pair1133
    1133 pair_query1133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1321 pair1133
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1321 pair1133
      23 56 19 50 0
      0 0 0 0
      pair_query1321.permutations pair_query1133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1321 pair1133
        1321 1133 19 2 8 4 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1321 pair_query1133
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 19 50 56
        160 2 20 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1560 ordered_query3406
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0566 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 50 19 56
        179 3 1 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1591 ordered_query1329
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 19 50 23
        179 3 13 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3771 ordered_query3373
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 50 19 23
        160 2 15 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3802 ordered_query1296
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0445 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1321_1181 :
    rowColumnCheck integerGrams directData pair1321 1181 = true := by
  apply row_decoded_column integerGrams directData pair1321 pair1181
    1181 pair_query1181.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1321 pair1181
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1321 pair1181
      23 56 20 51 0
      0 0 0 0
      pair_query1321.permutations pair_query1181.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1321 pair1181
        1321 1181 19 2 8 5 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1321 pair_query1181
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 20 51 56
        36 2 20 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1561 ordered_query3473
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0566 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 51 20 56
        55 3 1 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1592 ordered_query1396
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 20 51 23
        55 3 13 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3772 ordered_query3440
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 51 20 23
        36 2 15 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3803 ordered_query1363
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0445 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1321_1228 :
    rowColumnCheck integerGrams directData pair1321 1228 = true := by
  apply row_decoded_column integerGrams directData pair1321 pair1228
    1228 pair_query1228.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1321 pair1228
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1321 pair1228
      23 56 21 52 0
      0 0 0 0
      pair_query1321.permutations pair_query1228.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1321 pair1228
        1321 1228 19 2 8 6 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1321 pair_query1228
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 21 52 56
        100 2 20 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1562 ordered_query3540
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0566 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 52 21 56
        119 3 1 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1593 ordered_query1463
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 21 52 23
        119 3 13 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3773 ordered_query3507
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 52 21 23
        100 2 15 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3804 ordered_query1430
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0445 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1321_1274 :
    rowColumnCheck integerGrams directData pair1321 1274 = true := by
  apply row_decoded_column integerGrams directData pair1321 pair1274
    1274 pair_query1274.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1321 pair1274
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1321 pair1274
      23 56 22 53 0
      0 0 0 0
      pair_query1321.permutations pair_query1274.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1321 pair1274
        1321 1274 19 2 8 7 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1321 pair_query1274
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 22 53 56
        96 2 20 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1563 ordered_query3607
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0566 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 53 22 56
        115 3 1 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1594 ordered_query1530
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 22 53 23
        115 3 13 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3774 ordered_query3574
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 53 22 23
        96 2 15 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3805 ordered_query1497
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0445 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1321_1321 :
    rowColumnCheck integerGrams directData pair1321 1321 = true := by
  apply row_decoded_column integerGrams directData pair1321 pair1321
    1321 pair_query1321.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1321 pair1321
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1321 pair1321
      23 56 23 56 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query1321.permutations pair_query1321.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1321 pair1321
        1321 1321 19 2 8 8 14
        1 1 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query1321 pair_query1321
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0120 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 23 56 56
        0 0 23 56 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query1564 ordered_query3808
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1597 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 56 23 56
        19 2 8 8 28
        1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query1597 ordered_query1597
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 23 56 23
        19 2 19 19 28
        1 1 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query3775 ordered_query3775
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0551 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 56 23 23
        0 0 56 23 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query3808 ordered_query1564
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3775 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_1321_1600 :
    rowColumnCheck integerGrams directData pair1321 1600 = true := by
  apply row_decoded_column integerGrams directData pair1321 pair1600
    1600 pair_query1600.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1321 pair1600
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1321 pair1600
      23 56 30 55 (-184442809528552495319483134050)
      (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325)
      pair_query1321.permutations pair_query1600.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1321 pair1600
        1321 1600 19 2 8 9 14
        1 1 (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query1321 pair_query1600
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 30 55 56
        2 1 20 28 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query1571 ordered_query3741
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0828 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 55 30 56
        17 1 8 9 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query1596 ordered_query2066
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0329 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 30 55 23
        17 1 19 18 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query3782 ordered_query3708
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0778 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 55 30 23
        2 1 38 30 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query3807 ordered_query2033
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1550 (by decide +kernel))
  · exact scalar030_02

theorem coefficient_1321_1840 :
    rowColumnCheck integerGrams directData pair1321 1840 = true := by
  apply row_decoded_column integerGrams directData pair1321 pair1840
    1840 pair_query1840.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1321 pair1840
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1321 pair1840
      23 56 37 64 181455657647865285794310501300
      (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730)
      pair_query1321.permutations pair_query1840.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1321 pair1840
        1321 1840 19 2 8 10 14
        1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query1321 pair_query1840
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0122 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 37 64 56
        35 2 1 26 28
        1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query1578 ordered_query4344
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 64 37 56
        48 2 8 24 28
        (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query1605 ordered_query2535
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 37 64 23
        48 2 21 19 28
        (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query3789 ordered_query4311
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0607 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 64 37 23
        35 2 23 10 28
        (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query3816 ordered_query2502
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0654 (by decide +kernel))
  · exact scalar047_00

theorem coefficient_1321_2015 :
    rowColumnCheck integerGrams directData pair1321 2015 = true := by
  apply row_decoded_column integerGrams directData pair1321 pair2015
    2015 pair_query2015.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1321 pair2015
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1321 pair2015
      23 56 44 57 (-181455657647865285794310501300)
      34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675
      pair_query1321.permutations pair_query2015.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1321 pair2015
        1321 2015 19 2 8 11 14
        1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query1321 pair_query2015
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 44 57 56
        33 2 8 24 28
        (-1) 1 (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query1585 ordered_query3875
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 57 44 56
        50 2 1 26 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query1598 ordered_query3004
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 44 57 23
        50 2 23 10 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query3796 ordered_query3842
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0654 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 57 44 23
        33 2 21 19 28
        1 (-1) (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query3809 ordered_query2971
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0607 (by decide +kernel))
  · exact scalar030_01

theorem coefficient_1321_2046 :
    rowColumnCheck integerGrams directData pair1321 2046 = true := by
  apply row_decoded_column integerGrams directData pair1321 pair2046
    2046 pair_query2046.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1321 pair2046
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1321 pair2046
      23 56 45 66 0
      0 0 0 0
      pair_query1321.permutations pair_query2046.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1321 pair2046
        1321 2046 19 2 8 12 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1321 pair_query2046
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 45 66 56
        1 1 8 39 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1586 ordered_query4478
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0359 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 66 45 56
        18 2 8 26 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1607 ordered_query3071
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 45 66 23
        18 2 23 19 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3797 ordered_query4445
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0663 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 66 45 23
        1 1 29 18 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3818 ordered_query3038
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1178 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1321_2066 :
    rowColumnCheck integerGrams directData pair1321 2066 = true := by
  apply row_decoded_column integerGrams directData pair1321 pair2066
    2066 pair_query2066.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1321 pair2066
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1321 pair2066
      23 56 46 65 0
      0 0 0 0
      pair_query1321.permutations pair_query2066.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1321 pair2066
        1321 2066 19 2 8 13 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1321 pair_query2066
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 46 65 56
        3 2 8 26 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1587 ordered_query4411
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 65 46 56
        16 1 8 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1606 ordered_query3138
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0359 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 46 65 23
        16 1 29 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3798 ordered_query4378
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 65 46 23
        3 2 23 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3817 ordered_query3105
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0663 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1322_0065 :
    rowColumnCheck integerGrams directData pair1322 65 = true := by
  apply row_decoded_column integerGrams directData pair1322 pair0065
    65 pair_query0065.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1322 pair0065
    23865452385123749400000000000 0 4
    (67398836537597635182308316120 + ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1322 pair0065
      23 57 0 65 67398836537597635182308316120
      (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110)
      pair_query1322.permutations pair_query0065.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1322 pair0065
        1322 65 50 2 1 0 14
        1 1 67398836537597635182308316120 67398836537597635182308316120
        _ _ IntegerQuarticData.holo2 pair_query1322 pair_query0065
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 0 65 57
        34 1 10 19 40
        1 1 (-39631453122590399246896669950) (-39631453122590399246896669950) IntegerQuarticData.mixed1
        ordered_query1541 ordered_query4412
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0419 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 65 0 57
        16 1 8 0 40
        1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1
        ordered_query1606 ordered_query0057
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0320 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 0 65 23
        16 1 10 18 40
        1 1 (-39631453122590399246896669950) (-39631453122590399246896669950) IntegerQuarticData.mixed1
        ordered_query3819 ordered_query4378
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0418 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 65 0 23
        34 1 9 0 40
        1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1
        ordered_query3884 ordered_query0023
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0360 (by decide +kernel))
  · exact scalar030_05

theorem coefficient_1322_1002 :
    rowColumnCheck integerGrams directData pair1322 1002 = true := by
  apply row_decoded_column integerGrams directData pair1322 pair1002
    1002 pair_query1002.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1322 pair1002
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1322 pair1002
      23 57 16 66 0
      0 0 0 0
      pair_query1322.permutations pair_query1002.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1322 pair1002
        1322 1002 50 2 1 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1322 pair_query1002
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 16 66 57
        32 1 20 19 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1557 ordered_query4479
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0819 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 66 16 57
        18 2 8 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1607 ordered_query1129
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 16 66 23
        18 2 10 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3835 ordered_query4445
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 66 16 23
        32 1 9 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3885 ordered_query1095
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0390 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1322_1322 :
    rowColumnCheck integerGrams directData pair1322 1322 = true := by
  apply row_decoded_column integerGrams directData pair1322 pair1322
    1322 pair_query1322.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1322 pair1322
    23865452385123749400000000000 16 4
    (59470379323669476077822786880 + (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1322 pair1322
      23 57 23 57 59470379323669476077822786880
      47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960
      pair_query1322.permutations pair_query1322.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1322 pair1322
        1322 1322 50 2 1 1 14
        1 1 59470379323669476077822786880 59470379323669476077822786880
        _ _ IntegerQuarticData.holo2 pair_query1322 pair_query1322
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 23 57 57
        0 0 23 57 67
        1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0
        ordered_query1564 ordered_query3876
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1598 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 57 23 57
        50 2 1 1 28
        1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2
        ordered_query1598 ordered_query1598
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 23 57 23
        50 2 10 10 28
        1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2
        ordered_query3842 ordered_query3842
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0290 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 57 23 23
        0 0 57 23 67
        1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0
        ordered_query3876 ordered_query1564
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3842 (by decide +kernel))
  · exact scalar030_07

theorem coefficient_1322_1366 :
    rowColumnCheck integerGrams directData pair1322 1366 = true := by
  apply row_decoded_column integerGrams directData pair1322 pair1366
    1366 pair_query1366.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1322 pair1366
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1322 pair1366
      23 57 24 58 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query1322.permutations pair_query1366.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1322 pair1366
        1322 1366 50 2 1 2 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query1322 pair_query1366
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 24 58 57
        8 1 5 19 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1565 ordered_query3943
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0219 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 58 24 57
        58 3 1 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1599 ordered_query1665
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 24 58 23
        58 3 7 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3843 ordered_query3909
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 58 24 23
        8 1 9 15 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3877 ordered_query1631
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0375 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_1322_1409 :
    rowColumnCheck integerGrams directData pair1322 1409 = true := by
  apply row_decoded_column integerGrams directData pair1322 pair1409
    1409 pair_query1409.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1322 pair1409
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1322 pair1409
      23 57 25 59 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query1322.permutations pair_query1409.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1322 pair1409
        1322 1409 50 2 1 3 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query1322 pair_query1409
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 25 59 57
        136 1 5 19 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1566 ordered_query4010
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0219 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 59 25 57
        186 3 1 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1600 ordered_query1732
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 25 59 23
        186 3 7 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3844 ordered_query3976
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 59 25 23
        136 1 9 15 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3878 ordered_query1698
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0375 (by decide +kernel))
  · exact scalar063_03

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1322_1451 :
    rowColumnCheck integerGrams directData pair1322 1451 = true := by
  apply row_decoded_column integerGrams directData pair1322 pair1451
    1451 pair_query1451.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1322 pair1451
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1322 pair1451
      23 57 26 60 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query1322.permutations pair_query1451.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1322 pair1451
        1322 1451 50 2 1 4 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query1322 pair_query1451
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 26 60 57
        128 1 5 19 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1567 ordered_query4077
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0219 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 60 26 57
        178 3 1 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1601 ordered_query1799
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 26 60 23
        178 3 7 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3845 ordered_query4043
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 60 26 23
        128 1 9 15 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3879 ordered_query1765
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0375 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_1322_1492 :
    rowColumnCheck integerGrams directData pair1322 1492 = true := by
  apply row_decoded_column integerGrams directData pair1322 pair1492
    1492 pair_query1492.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1322 pair1492
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1322 pair1492
      23 57 27 61 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query1322.permutations pair_query1492.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1322 pair1492
        1322 1492 50 2 1 5 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query1322 pair_query1492
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 27 61 57
        4 1 5 19 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1568 ordered_query4144
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0219 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 61 27 57
        54 3 1 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1602 ordered_query1866
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 27 61 23
        54 3 7 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3846 ordered_query4110
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 61 27 23
        4 1 9 15 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3880 ordered_query1832
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0375 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_1322_1532 :
    rowColumnCheck integerGrams directData pair1322 1532 = true := by
  apply row_decoded_column integerGrams directData pair1322 pair1532
    1532 pair_query1532.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1322 pair1532
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1322 pair1532
      23 57 28 62 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query1322.permutations pair_query1532.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1322 pair1532
        1322 1532 50 2 1 6 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query1322 pair_query1532
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 28 62 57
        68 1 5 19 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1569 ordered_query4211
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0219 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 62 28 57
        118 3 1 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1603 ordered_query1933
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 28 62 23
        118 3 7 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3847 ordered_query4177
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 62 28 23
        68 1 9 15 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3881 ordered_query1899
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0375 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_1322_1571 :
    rowColumnCheck integerGrams directData pair1322 1571 = true := by
  apply row_decoded_column integerGrams directData pair1322 pair1571
    1571 pair_query1571.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1322 pair1571
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1322 pair1571
      23 57 29 63 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query1322.permutations pair_query1571.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1322 pair1571
        1322 1571 50 2 1 7 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query1322 pair_query1571
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 29 63 57
        64 1 5 19 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1570 ordered_query4278
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0219 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 63 29 57
        114 3 1 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1604 ordered_query2000
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 29 63 23
        114 3 7 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3848 ordered_query4244
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 63 29 23
        64 1 9 15 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3882 ordered_query1966
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0375 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_1322_1609 :
    rowColumnCheck integerGrams directData pair1322 1609 = true := by
  apply row_decoded_column integerGrams directData pair1322 pair1609
    1609 pair_query1609.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1322 pair1609
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1322 pair1609
      23 57 30 64 0
      0 0 0 0
      pair_query1322.permutations pair_query1609.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1322 pair1609
        1322 1609 50 2 1 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1322 pair_query1609
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 30 64 57
        2 1 20 19 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1571 ordered_query4345
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0819 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 64 30 57
        48 2 8 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1605 ordered_query2067
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 30 64 23
        48 2 10 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3849 ordered_query4311
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 64 30 23
        2 1 9 30 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3883 ordered_query2033
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0390 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1322_1831 :
    rowColumnCheck integerGrams directData pair1322 1831 = true := by
  apply row_decoded_column integerGrams directData pair1322 pair1831
    1831 pair_query1831.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1322 pair1831
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1322 pair1831
      23 57 37 55 0
      0 0 0 0
      pair_query1322.permutations pair_query1831.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1322 pair1831
        1322 1831 50 2 1 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1322 pair_query1831
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 37 55 57
        35 2 1 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1578 ordered_query3742
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 55 37 57
        17 1 8 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1596 ordered_query2536
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0340 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 37 55 23
        17 1 30 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3856 ordered_query3708
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1218 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 55 37 23
        35 2 24 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3874 ordered_query2502
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0682 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1322_2014 :
    rowColumnCheck integerGrams directData pair1322 2014 = true := by
  apply row_decoded_column integerGrams directData pair1322 pair2014
    2014 pair_query2014.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1322 pair2014
    23865452385123749400000000000 0 (-4)
    ((-48757056057902854962638029692) + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1322 pair2014
      23 57 44 56 (-48757056057902854962638029692)
      36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423
      pair_query1322.permutations pair_query2014.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1322 pair2014
        1322 2014 50 2 1 13 14
        1 1 (-48757056057902854962638029692) (-48757056057902854962638029692)
        _ _ IntegerQuarticData.holo2 pair_query1322 pair_query2014
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 44 56 57
        33 2 8 21 28
        (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query1585 ordered_query3809
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 56 44 57
        19 2 8 21 28
        1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query1597 ordered_query3005
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 44 56 23
        19 2 24 19 28
        (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query3863 ordered_query3775
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0691 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 56 44 23
        33 2 24 19 28
        1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query3875 ordered_query2971
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0691 (by decide +kernel))
  · exact scalar056_00

theorem coefficient_1322_2027 :
    rowColumnCheck integerGrams directData pair1322 2027 = true := by
  apply row_decoded_column integerGrams directData pair1322 pair2027
    2027 pair_query2027.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1322 pair2027
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1322 pair2027
      23 57 45 47 0
      0 0 0 0
      pair_query1322.permutations pair_query2027.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1322 pair2027
        1322 2027 50 2 1 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1322 pair_query2027
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 45 47 57
        1 1 8 20 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1586 ordered_query3206
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0340 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 47 45 57
        51 2 1 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1588 ordered_query3072
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 45 47 23
        51 2 24 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3864 ordered_query3172
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0682 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 47 45 23
        1 1 30 18 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3866 ordered_query3038
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1218 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1322_2055 :
    rowColumnCheck integerGrams directData pair1322 2055 = true := by
  apply row_decoded_column integerGrams directData pair1322 pair2055
    2055 pair_query2055.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1322 pair2055
    23865452385123749400000000000 0 4
    (48757056057902854962638029692 + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1322 pair2055
      23 57 46 54 48757056057902854962638029692
      (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423)
      pair_query1322.permutations pair_query2055.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1322 pair2055
        1322 2055 50 2 1 12 14
        1 1 48757056057902854962638029692 48757056057902854962638029692
        _ _ IntegerQuarticData.holo2 pair_query1322 pair_query2055
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 46 54 57
        3 2 8 21 28
        1 1 (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query1587 ordered_query3675
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 54 46 57
        49 2 8 21 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query1595 ordered_query3139
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 46 54 23
        49 2 24 19 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query3865 ordered_query3641
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0691 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 54 46 23
        3 2 24 19 28
        1 1 (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query3873 ordered_query3105
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0691 (by decide +kernel))
  · exact scalar056_12

theorem coefficient_1323_0131 :
    rowColumnCheck integerGrams directData pair1323 131 = true := by
  apply row_decoded_column integerGrams directData pair1323 pair0131
    131 pair_query0131.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1323 pair0131
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1323 pair0131
      23 58 1 65 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query1323.permutations pair_query0131.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1323 pair0131
        1323 131 58 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1323 pair_query0131
        holo_map058 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 1 65 58
        42 2 10 16 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1542 ordered_query4413
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 65 1 58
        16 1 8 1 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1606 ordered_query0125
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0321 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 1 65 23
        16 1 11 18 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3887 ordered_query4378
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0458 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 65 1 23
        42 2 7 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3951 ordered_query0090
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0197 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_1323_1052 :
    rowColumnCheck integerGrams directData pair1323 1052 = true := by
  apply row_decoded_column integerGrams directData pair1323 pair1052
    1052 pair_query1052.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1323 pair1052
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1323 pair1052
      23 58 17 66 0
      0 0 0 0
      pair_query1323.permutations pair_query1052.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1323 pair1052
        1323 1052 58 3 1 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1323 pair_query1052
        holo_map058 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 17 66 58
        40 2 20 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1558 ordered_query4480
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0576 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 66 17 58
        18 2 8 2 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1607 ordered_query1197
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 17 66 23
        18 2 11 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3903 ordered_query4445
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0327 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 66 17 23
        40 2 7 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3952 ordered_query1162
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0221 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1323_1323 :
    rowColumnCheck integerGrams directData pair1323 1323 = true := by
  apply row_decoded_column integerGrams directData pair1323 pair1323
    1323 pair_query1323.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1323 pair1323
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1323 pair1323
      23 58 23 58 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query1323.permutations pair_query1323.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1323 pair1323
        1323 1323 58 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query1323 pair_query1323
        holo_map058 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 23 58 58
        0 0 23 58 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1564 ordered_query3944
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1599 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 58 23 58
        58 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query1599 ordered_query1599
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 23 58 23
        58 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query3909 ordered_query3909
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 58 23 23
        0 0 58 23 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3944 ordered_query1564
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3909 (by decide +kernel))
  · exact scalar030_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1323_1365 :
    rowColumnCheck integerGrams directData pair1323 1365 = true := by
  apply row_decoded_column integerGrams directData pair1323 pair1365
    1365 pair_query1365.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1323 pair1365
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1323 pair1365
      23 58 24 57 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query1323.permutations pair_query1365.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1323 pair1365
        1323 1365 58 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1323 pair_query1365
        holo_map058 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 24 57 58
        8 1 5 9 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1565 ordered_query3877
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 57 24 58
        50 2 1 2 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1598 ordered_query1666
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 24 57 23
        50 2 11 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3910 ordered_query3842
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 57 24 23
        8 1 19 15 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3943 ordered_query1631
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0775 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_1323_1410 :
    rowColumnCheck integerGrams directData pair1323 1410 = true := by
  apply row_decoded_column integerGrams directData pair1323 pair1410
    1410 pair_query1410.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1323 pair1410
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1323 pair1410
      23 58 25 60 0
      0 0 0 0
      pair_query1323.permutations pair_query1410.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1323 pair1410
        1323 1410 58 3 1 3 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1323 pair_query1410
        holo_map058 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 25 60 58
        136 1 5 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1566 ordered_query4078
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 60 25 58
        178 3 1 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1601 ordered_query1733
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 25 60 23
        178 3 10 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3911 ordered_query4043
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 60 25 23
        136 1 29 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3946 ordered_query1698
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1175 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1323_1450 :
    rowColumnCheck integerGrams directData pair1323 1450 = true := by
  apply row_decoded_column integerGrams directData pair1323 pair1450
    1450 pair_query1450.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1323 pair1450
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1323 pair1450
      23 58 26 59 0
      0 0 0 0
      pair_query1323.permutations pair_query1450.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1323 pair1450
        1323 1450 58 3 1 4 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1323 pair_query1450
        holo_map058 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 26 59 58
        128 1 5 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1567 ordered_query4011
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 59 26 58
        186 3 1 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1600 ordered_query1800
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 26 59 23
        186 3 9 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3912 ordered_query3976
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 59 26 23
        128 1 39 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3945 ordered_query1765
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1575 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1323_1645 :
    rowColumnCheck integerGrams directData pair1323 1645 = true := by
  apply row_decoded_column integerGrams directData pair1323 pair1645
    1645 pair_query1645.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1323 pair1645
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1323 pair1645
      23 58 31 64 0
      0 0 0 0
      pair_query1323.permutations pair_query1645.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1323 pair1645
        1323 1645 58 3 1 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1323 pair_query1645
        holo_map058 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 31 64 58
        10 2 20 16 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1572 ordered_query4346
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0576 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 64 31 58
        48 2 8 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1605 ordered_query2135
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 31 64 23
        48 2 11 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3917 ordered_query4311
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0327 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 64 31 23
        10 2 7 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3950 ordered_query2100
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0221 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1323_1860 :
    rowColumnCheck integerGrams directData pair1323 1860 = true := by
  apply row_decoded_column integerGrams directData pair1323 pair1860
    1860 pair_query1860.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1323 pair1860
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1323 pair1860
      23 58 38 55 0
      0 0 0 0
      pair_query1323.permutations pair_query1860.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1323 pair1860
        1323 1860 58 3 1 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1323 pair_query1860
        holo_map058 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 38 55 58
        43 3 1 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1579 ordered_query3743
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 55 38 58
        17 1 8 21 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1596 ordered_query2604
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0341 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 38 55 23
        17 1 31 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3924 ordered_query3708
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 55 38 23
        43 3 16 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3941 ordered_query2569
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1323_2028 :
    rowColumnCheck integerGrams directData pair1323 2028 = true := by
  apply row_decoded_column integerGrams directData pair1323 pair2028
    2028 pair_query2028.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1323 pair2028
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1323 pair2028
      23 58 45 48 0
      0 0 0 0
      pair_query1323.permutations pair_query2028.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1323 pair2028
        1323 2028 58 3 1 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1323 pair_query2028
        holo_map058 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 45 48 58
        1 1 8 21 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1586 ordered_query3274
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0341 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 48 45 58
        59 3 1 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1589 ordered_query3073
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 45 48 23
        59 3 16 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3931 ordered_query3239
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 48 45 23
        1 1 31 18 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3934 ordered_query3038
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1258 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1324_0196 :
    rowColumnCheck integerGrams directData pair1324 196 = true := by
  apply row_decoded_column integerGrams directData pair1324 pair0196
    196 pair_query0196.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1324 pair0196
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1324 pair0196
      23 59 2 65 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query1324.permutations pair_query0196.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1324 pair0196
        1324 196 186 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1324 pair_query0196
        holo_map186 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 2 65 59
        170 2 10 16 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1543 ordered_query4414
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 65 2 59
        16 1 8 2 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1606 ordered_query0193
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 2 65 23
        16 1 12 18 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3955 ordered_query4378
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0498 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 65 2 23
        170 2 7 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4018 ordered_query0157
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0197 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_1324_1101 :
    rowColumnCheck integerGrams directData pair1324 1101 = true := by
  apply row_decoded_column integerGrams directData pair1324 pair1101
    1101 pair_query1101.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1324 pair1101
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1324 pair1101
      23 59 18 66 0
      0 0 0 0
      pair_query1324.permutations pair_query1101.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1324 pair1101
        1324 1101 186 3 1 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1324 pair_query1101
        holo_map186 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 18 66 59
        168 2 20 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1559 ordered_query4481
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0576 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 66 18 59
        18 2 8 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1607 ordered_query1265
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 18 66 23
        18 2 12 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3971 ordered_query4445
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0355 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 66 18 23
        168 2 7 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4019 ordered_query1229
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0221 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1324_1324 :
    rowColumnCheck integerGrams directData pair1324 1324 = true := by
  apply row_decoded_column integerGrams directData pair1324 pair1324
    1324 pair_query1324.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1324 pair1324
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1324 pair1324
      23 59 23 59 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query1324.permutations pair_query1324.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1324 pair1324
        1324 1324 186 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query1324 pair_query1324
        holo_map186 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 23 59 59
        0 0 23 59 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1564 ordered_query4012
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1600 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 59 23 59
        186 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query1600 ordered_query1600
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 23 59 23
        186 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query3976 ordered_query3976
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 59 23 23
        0 0 59 23 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query4012 ordered_query1564
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3976 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_1324_1368 :
    rowColumnCheck integerGrams directData pair1324 1368 = true := by
  apply row_decoded_column integerGrams directData pair1324 pair1368
    1368 pair_query1368.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1324 pair1368
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1324 pair1368
      23 59 24 60 0
      0 0 0 0
      pair_query1324.permutations pair_query1368.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1324 pair1368
        1324 1368 186 3 1 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1324 pair_query1368
        holo_map186 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 24 60 59
        8 1 5 39 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1565 ordered_query4079
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 60 24 59
        178 3 1 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1601 ordered_query1667
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 24 60 23
        178 3 9 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3977 ordered_query4043
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 60 24 23
        8 1 29 15 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4013 ordered_query1631
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1175 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1324_1407 :
    rowColumnCheck integerGrams directData pair1324 1407 = true := by
  apply row_decoded_column integerGrams directData pair1324 pair1407
    1407 pair_query1407.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1324 pair1407
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1324 pair1407
      23 59 25 57 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query1324.permutations pair_query1407.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1324 pair1407
        1324 1407 186 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1324 pair_query1407
        holo_map186 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 25 57 59
        136 1 5 9 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1566 ordered_query3878
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 57 25 59
        50 2 1 3 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1598 ordered_query1734
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 25 57 23
        50 2 12 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3978 ordered_query3842
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0346 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 57 25 23
        136 1 19 15 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4010 ordered_query1698
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0775 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_1324_1449 :
    rowColumnCheck integerGrams directData pair1324 1449 = true := by
  apply row_decoded_column integerGrams directData pair1324 pair1449
    1449 pair_query1449.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1324 pair1449
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1324 pair1449
      23 59 26 58 0
      0 0 0 0
      pair_query1324.permutations pair_query1449.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1324 pair1449
        1324 1449 186 3 1 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1324 pair_query1449
        holo_map186 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 26 58 59
        128 1 5 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1567 ordered_query3945
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 58 26 59
        58 3 1 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1599 ordered_query1801
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 26 58 23
        58 3 9 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3979 ordered_query3909
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 58 26 23
        128 1 29 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4011 ordered_query1765
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1175 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1324_1680 :
    rowColumnCheck integerGrams directData pair1324 1680 = true := by
  apply row_decoded_column integerGrams directData pair1324 pair1680
    1680 pair_query1680.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1324 pair1680
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1324 pair1680
      23 59 32 64 0
      0 0 0 0
      pair_query1324.permutations pair_query1680.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1324 pair1680
        1324 1680 186 3 1 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1324 pair_query1680
        holo_map186 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 32 64 59
        138 2 20 16 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1573 ordered_query4347
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0576 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 64 32 59
        48 2 8 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1605 ordered_query2203
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 32 64 23
        48 2 12 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3985 ordered_query4311
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0355 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 64 32 23
        138 2 7 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4017 ordered_query2167
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0221 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1324_1888 :
    rowColumnCheck integerGrams directData pair1324 1888 = true := by
  apply row_decoded_column integerGrams directData pair1324 pair1888
    1888 pair_query1888.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1324 pair1888
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1324 pair1888
      23 59 39 55 0
      0 0 0 0
      pair_query1324.permutations pair_query1888.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1324 pair1888
        1324 1888 186 3 1 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1324 pair_query1888
        holo_map186 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 39 55 59
        171 3 1 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1580 ordered_query3744
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 55 39 59
        17 1 8 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1596 ordered_query2672
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0342 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 39 55 23
        17 1 32 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3992 ordered_query3708
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 55 39 23
        171 3 16 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4008 ordered_query2636
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1324_2029 :
    rowColumnCheck integerGrams directData pair1324 2029 = true := by
  apply row_decoded_column integerGrams directData pair1324 pair2029
    2029 pair_query2029.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1324 pair2029
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1324 pair2029
      23 59 45 49 0
      0 0 0 0
      pair_query1324.permutations pair_query2029.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1324 pair2029
        1324 2029 186 3 1 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1324 pair_query2029
        holo_map186 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 45 49 59
        1 1 8 22 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1586 ordered_query3342
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0342 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 49 45 59
        187 3 1 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1590 ordered_query3074
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 45 49 23
        187 3 16 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3998 ordered_query3306
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 49 45 23
        1 1 32 18 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4002 ordered_query3038
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1298 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1325_0260 :
    rowColumnCheck integerGrams directData pair1325 260 = true := by
  apply row_decoded_column integerGrams directData pair1325 pair0260
    260 pair_query0260.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1325 pair0260
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1325 pair0260
      23 60 3 65 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query1325.permutations pair_query0260.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1325 pair0260
        1325 260 178 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1325 pair_query0260
        holo_map178 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 3 65 60
        162 2 10 16 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1544 ordered_query4415
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 65 3 60
        16 1 8 3 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1606 ordered_query0261
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 3 65 23
        16 1 13 18 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4023 ordered_query4378
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0538 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 65 3 23
        162 2 7 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4085 ordered_query0224
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0197 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_1325_1149 :
    rowColumnCheck integerGrams directData pair1325 1149 = true := by
  apply row_decoded_column integerGrams directData pair1325 pair1149
    1149 pair_query1149.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1325 pair1149
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1325 pair1149
      23 60 19 66 0
      0 0 0 0
      pair_query1325.permutations pair_query1149.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1325 pair1149
        1325 1149 178 3 1 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1325 pair_query1149
        holo_map178 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 19 66 60
        160 2 20 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1560 ordered_query4482
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0576 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 66 19 60
        18 2 8 4 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1607 ordered_query1333
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 19 66 23
        18 2 13 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4039 ordered_query4445
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0383 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 66 19 23
        160 2 7 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4086 ordered_query1296
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0221 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1325_1325 :
    rowColumnCheck integerGrams directData pair1325 1325 = true := by
  apply row_decoded_column integerGrams directData pair1325 pair1325
    1325 pair_query1325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1325 pair1325
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1325 pair1325
      23 60 23 60 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query1325.permutations pair_query1325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1325 pair1325
        1325 1325 178 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query1325 pair_query1325
        holo_map178 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 23 60 60
        0 0 23 60 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1564 ordered_query4080
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1601 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 60 23 60
        178 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query1601 ordered_query1601
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 23 60 23
        178 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query4043 ordered_query4043
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 60 23 23
        0 0 60 23 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query4080 ordered_query1564
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4043 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_1325_1367 :
    rowColumnCheck integerGrams directData pair1325 1367 = true := by
  apply row_decoded_column integerGrams directData pair1325 pair1367
    1367 pair_query1367.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1325 pair1367
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1325 pair1367
      23 60 24 59 0
      0 0 0 0
      pair_query1325.permutations pair_query1367.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1325 pair1367
        1325 1367 178 3 1 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1325 pair_query1367
        holo_map178 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 24 59 60
        8 1 5 29 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1565 ordered_query4013
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 59 24 60
        186 3 1 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1600 ordered_query1668
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 24 59 23
        186 3 10 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4044 ordered_query3976
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 59 24 23
        8 1 39 15 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4079 ordered_query1631
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1575 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1325_1408 :
    rowColumnCheck integerGrams directData pair1325 1408 = true := by
  apply row_decoded_column integerGrams directData pair1325 pair1408
    1408 pair_query1408.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1325 pair1408
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1325 pair1408
      23 60 25 58 0
      0 0 0 0
      pair_query1325.permutations pair_query1408.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1325 pair1408
        1325 1408 178 3 1 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1325 pair_query1408
        holo_map178 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 25 58 60
        136 1 5 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1566 ordered_query3946
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 58 25 60
        58 3 1 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1599 ordered_query1735
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 25 58 23
        58 3 10 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4045 ordered_query3909
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 58 25 23
        136 1 39 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4078 ordered_query1698
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1575 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1325_1448 :
    rowColumnCheck integerGrams directData pair1325 1448 = true := by
  apply row_decoded_column integerGrams directData pair1325 pair1448
    1448 pair_query1448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1325 pair1448
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1325 pair1448
      23 60 26 57 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query1325.permutations pair_query1448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1325 pair1448
        1325 1448 178 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1325 pair_query1448
        holo_map178 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 26 57 60
        128 1 5 9 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1567 ordered_query3879
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 57 26 60
        50 2 1 4 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1598 ordered_query1802
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 26 57 23
        50 2 13 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4046 ordered_query3842
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0374 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 57 26 23
        128 1 19 15 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4077 ordered_query1765
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0775 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_1325_1714 :
    rowColumnCheck integerGrams directData pair1325 1714 = true := by
  apply row_decoded_column integerGrams directData pair1325 pair1714
    1714 pair_query1714.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1325 pair1714
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1325 pair1714
      23 60 33 64 0
      0 0 0 0
      pair_query1325.permutations pair_query1714.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1325 pair1714
        1325 1714 178 3 1 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1325 pair_query1714
        holo_map178 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 33 64 60
        130 2 20 16 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1574 ordered_query4348
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0576 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 64 33 60
        48 2 8 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1605 ordered_query2271
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 33 64 23
        48 2 13 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4053 ordered_query4311
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0383 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 64 33 23
        130 2 7 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4084 ordered_query2234
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0221 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1325_1915 :
    rowColumnCheck integerGrams directData pair1325 1915 = true := by
  apply row_decoded_column integerGrams directData pair1325 pair1915
    1915 pair_query1915.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1325 pair1915
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1325 pair1915
      23 60 40 55 0
      0 0 0 0
      pair_query1325.permutations pair_query1915.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1325 pair1915
        1325 1915 178 3 1 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1325 pair_query1915
        holo_map178 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 40 55 60
        163 3 1 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1581 ordered_query3745
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 55 40 60
        17 1 8 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1596 ordered_query2740
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0343 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 40 55 23
        17 1 33 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4060 ordered_query3708
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1338 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 55 40 23
        163 3 16 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4075 ordered_query2703
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1325_2030 :
    rowColumnCheck integerGrams directData pair1325 2030 = true := by
  apply row_decoded_column integerGrams directData pair1325 pair2030
    2030 pair_query2030.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1325 pair2030
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1325 pair2030
      23 60 45 50 0
      0 0 0 0
      pair_query1325.permutations pair_query2030.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1325 pair2030
        1325 2030 178 3 1 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1325 pair_query2030
        holo_map178 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 45 50 60
        1 1 8 23 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1586 ordered_query3410
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0343 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 50 45 60
        179 3 1 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1591 ordered_query3075
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 45 50 23
        179 3 16 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4065 ordered_query3373
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 50 45 23
        1 1 33 18 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4070 ordered_query3038
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1338 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1326_0323 :
    rowColumnCheck integerGrams directData pair1326 323 = true := by
  apply row_decoded_column integerGrams directData pair1326 pair0323
    323 pair_query0323.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1326 pair0323
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1326 pair0323
      23 61 4 65 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query1326.permutations pair_query0323.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1326 pair0323
        1326 323 54 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1326 pair_query0323
        holo_map054 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 4 65 61
        38 2 10 16 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1545 ordered_query4416
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 65 4 61
        16 1 8 4 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1606 ordered_query0329
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0324 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 4 65 23
        16 1 14 18 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4091 ordered_query4378
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0578 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 65 4 23
        38 2 7 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4152 ordered_query0291
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0197 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_1326_1196 :
    rowColumnCheck integerGrams directData pair1326 1196 = true := by
  apply row_decoded_column integerGrams directData pair1326 pair1196
    1196 pair_query1196.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1326 pair1196
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1326 pair1196
      23 61 20 66 0
      0 0 0 0
      pair_query1326.permutations pair_query1196.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1326 pair1196
        1326 1196 54 3 1 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1326 pair_query1196
        holo_map054 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 20 66 61
        36 2 20 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1561 ordered_query4483
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0576 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 66 20 61
        18 2 8 5 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1607 ordered_query1401
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 20 66 23
        18 2 14 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4107 ordered_query4445
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0411 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 66 20 23
        36 2 7 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4153 ordered_query1363
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0221 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1326_1326 :
    rowColumnCheck integerGrams directData pair1326 1326 = true := by
  apply row_decoded_column integerGrams directData pair1326 pair1326
    1326 pair_query1326.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1326 pair1326
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1326 pair1326
      23 61 23 61 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query1326.permutations pair_query1326.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1326 pair1326
        1326 1326 54 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query1326 pair_query1326
        holo_map054 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 23 61 61
        0 0 23 61 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1564 ordered_query4148
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1602 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 61 23 61
        54 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query1602 ordered_query1602
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 23 61 23
        54 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query4110 ordered_query4110
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 61 23 23
        0 0 61 23 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query4148 ordered_query1564
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4110 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_1326_1488 :
    rowColumnCheck integerGrams directData pair1326 1488 = true := by
  apply row_decoded_column integerGrams directData pair1326 pair1488
    1488 pair_query1488.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1326 pair1488
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1326 pair1488
      23 61 27 57 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query1326.permutations pair_query1488.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1326 pair1488
        1326 1488 54 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1326 pair_query1488
        holo_map054 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 27 57 61
        4 1 5 9 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1568 ordered_query3880
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 57 27 61
        50 2 1 5 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1598 ordered_query1870
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 27 57 23
        50 2 14 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4114 ordered_query3842
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0402 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 57 27 23
        4 1 19 15 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4144 ordered_query1832
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0775 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_1326_1533 :
    rowColumnCheck integerGrams directData pair1326 1533 = true := by
  apply row_decoded_column integerGrams directData pair1326 pair1533
    1533 pair_query1533.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1326 pair1533
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1326 pair1533
      23 61 28 63 0
      0 0 0 0
      pair_query1326.permutations pair_query1533.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1326 pair1533
        1326 1533 54 3 1 3 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1326 pair_query1533
        holo_map054 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 28 63 61
        68 1 5 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1569 ordered_query4282
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 63 28 61
        114 3 1 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1604 ordered_query1937
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 28 63 23
        114 3 10 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4115 ordered_query4244
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 63 28 23
        68 1 29 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4150 ordered_query1899
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1175 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1326_1570 :
    rowColumnCheck integerGrams directData pair1326 1570 = true := by
  apply row_decoded_column integerGrams directData pair1326 pair1570
    1570 pair_query1570.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1326 pair1570
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1326 pair1570
      23 61 29 62 0
      0 0 0 0
      pair_query1326.permutations pair_query1570.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1326 pair1570
        1326 1570 54 3 1 4 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1326 pair_query1570
        holo_map054 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 29 62 61
        64 1 5 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1570 ordered_query4215
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 62 29 61
        118 3 1 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1603 ordered_query2004
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 29 62 23
        118 3 9 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4116 ordered_query4177
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 62 29 23
        64 1 39 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4149 ordered_query1966
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1575 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1326_1747 :
    rowColumnCheck integerGrams directData pair1326 1747 = true := by
  apply row_decoded_column integerGrams directData pair1326 pair1747
    1747 pair_query1747.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1326 pair1747
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1326 pair1747
      23 61 34 64 0
      0 0 0 0
      pair_query1326.permutations pair_query1747.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1326 pair1747
        1326 1747 54 3 1 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1326 pair_query1747
        holo_map054 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 34 64 61
        6 2 20 16 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1575 ordered_query4349
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0576 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 64 34 61
        48 2 8 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1605 ordered_query2339
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 34 64 23
        48 2 14 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4121 ordered_query4311
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0411 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 64 34 23
        6 2 7 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4151 ordered_query2301
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0221 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1326_1941 :
    rowColumnCheck integerGrams directData pair1326 1941 = true := by
  apply row_decoded_column integerGrams directData pair1326 pair1941
    1941 pair_query1941.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1326 pair1941
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1326 pair1941
      23 61 41 55 0
      0 0 0 0
      pair_query1326.permutations pair_query1941.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1326 pair1941
        1326 1941 54 3 1 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1326 pair_query1941
        holo_map054 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 41 55 61
        39 3 1 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1582 ordered_query3746
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 55 41 61
        17 1 8 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1596 ordered_query2808
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0344 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 41 55 23
        17 1 34 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4128 ordered_query3708
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1378 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 55 41 23
        39 3 16 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4142 ordered_query2770
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1326_2031 :
    rowColumnCheck integerGrams directData pair1326 2031 = true := by
  apply row_decoded_column integerGrams directData pair1326 pair2031
    2031 pair_query2031.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1326 pair2031
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1326 pair2031
      23 61 45 51 0
      0 0 0 0
      pair_query1326.permutations pair_query2031.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1326 pair2031
        1326 2031 54 3 1 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1326 pair_query2031
        holo_map054 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 45 51 61
        1 1 8 24 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1586 ordered_query3478
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0344 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 51 45 61
        55 3 1 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1592 ordered_query3076
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 45 51 23
        55 3 16 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4132 ordered_query3440
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 51 45 23
        1 1 34 18 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4138 ordered_query3038
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1378 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1327_0565 :
    rowColumnCheck integerGrams directData pair1327 565 = true := by
  apply row_decoded_column integerGrams directData pair1327 pair0565
    565 pair_query0565.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1327 pair0565
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1327 pair0565
      23 62 8 65 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query1327.permutations pair_query0565.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1327 pair0565
        1327 565 118 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1327 pair_query0565
        holo_map118 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 8 65 62
        102 2 10 16 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1549 ordered_query4417
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 65 8 62
        16 1 8 5 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1606 ordered_query0598
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0325 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 8 65 23
        16 1 15 18 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4162 ordered_query4378
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0618 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 65 8 23
        102 2 7 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4219 ordered_query0559
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0197 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_1327_1242 :
    rowColumnCheck integerGrams directData pair1327 1242 = true := by
  apply row_decoded_column integerGrams directData pair1327 pair1242
    1242 pair_query1242.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1327 pair1242
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1327 pair1242
      23 62 21 66 0
      0 0 0 0
      pair_query1327.permutations pair_query1242.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1327 pair1242
        1327 1242 118 3 1 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1327 pair_query1242
        holo_map118 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 21 66 62
        100 2 20 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1562 ordered_query4484
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0576 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 66 21 62
        18 2 8 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1607 ordered_query1469
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 21 66 23
        18 2 15 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4175 ordered_query4445
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0439 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 66 21 23
        100 2 7 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4220 ordered_query1430
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0221 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1327_1327 :
    rowColumnCheck integerGrams directData pair1327 1327 = true := by
  apply row_decoded_column integerGrams directData pair1327 pair1327
    1327 pair_query1327.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1327 pair1327
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1327 pair1327
      23 62 23 62 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query1327.permutations pair_query1327.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1327 pair1327
        1327 1327 118 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query1327 pair_query1327
        holo_map118 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 23 62 62
        0 0 23 62 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1564 ordered_query4216
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1603 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 62 23 62
        118 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query1603 ordered_query1603
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 23 62 23
        118 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query4177 ordered_query4177
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 62 23 23
        0 0 62 23 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query4216 ordered_query1564
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4177 (by decide +kernel))
  · exact scalar030_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1327_1494 :
    rowColumnCheck integerGrams directData pair1327 1494 = true := by
  apply row_decoded_column integerGrams directData pair1327 pair1494
    1494 pair_query1494.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1327 pair1494
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1327 pair1494
      23 62 27 63 0
      0 0 0 0
      pair_query1327.permutations pair_query1494.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1327 pair1494
        1327 1494 118 3 1 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1327 pair_query1494
        holo_map118 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 27 63 62
        4 1 5 39 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1568 ordered_query4283
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 63 27 62
        114 3 1 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1604 ordered_query1871
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 27 63 23
        114 3 9 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4181 ordered_query4244
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 63 27 23
        4 1 29 15 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4217 ordered_query1832
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1175 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1327_1527 :
    rowColumnCheck integerGrams directData pair1327 1527 = true := by
  apply row_decoded_column integerGrams directData pair1327 pair1527
    1527 pair_query1527.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1327 pair1527
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1327 pair1527
      23 62 28 57 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query1327.permutations pair_query1527.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1327 pair1527
        1327 1527 118 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1327 pair_query1527
        holo_map118 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 28 57 62
        68 1 5 9 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1569 ordered_query3881
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 57 28 62
        50 2 1 6 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1598 ordered_query1938
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 28 57 23
        50 2 15 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4182 ordered_query3842
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0430 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 57 28 23
        68 1 19 15 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4211 ordered_query1899
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0775 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_1327_1569 :
    rowColumnCheck integerGrams directData pair1327 1569 = true := by
  apply row_decoded_column integerGrams directData pair1327 pair1569
    1569 pair_query1569.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1327 pair1569
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1327 pair1569
      23 62 29 61 0
      0 0 0 0
      pair_query1327.permutations pair_query1569.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1327 pair1569
        1327 1569 118 3 1 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1327 pair_query1569
        holo_map118 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 29 61 62
        64 1 5 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1570 ordered_query4149
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 61 29 62
        54 3 1 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1602 ordered_query2005
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 29 61 23
        54 3 9 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4183 ordered_query4110
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 61 29 23
        64 1 29 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4215 ordered_query1966
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1175 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1327_1779 :
    rowColumnCheck integerGrams directData pair1327 1779 = true := by
  apply row_decoded_column integerGrams directData pair1327 pair1779
    1779 pair_query1779.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1327 pair1779
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1327 pair1779
      23 62 35 64 0
      0 0 0 0
      pair_query1327.permutations pair_query1779.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1327 pair1779
        1327 1779 118 3 1 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1327 pair_query1779
        holo_map118 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 35 64 62
        70 2 20 16 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1576 ordered_query4350
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0576 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 64 35 62
        48 2 8 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1605 ordered_query2407
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 35 64 23
        48 2 15 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4189 ordered_query4311
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0439 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 64 35 23
        70 2 7 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4218 ordered_query2368
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0221 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1327_1966 :
    rowColumnCheck integerGrams directData pair1327 1966 = true := by
  apply row_decoded_column integerGrams directData pair1327 pair1966
    1966 pair_query1966.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1327 pair1966
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1327 pair1966
      23 62 42 55 0
      0 0 0 0
      pair_query1327.permutations pair_query1966.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1327 pair1966
        1327 1966 118 3 1 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1327 pair_query1966
        holo_map118 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 42 55 62
        103 3 1 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1583 ordered_query3747
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 55 42 62
        17 1 8 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1596 ordered_query2876
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0345 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 42 55 23
        17 1 35 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4196 ordered_query3708
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1418 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 55 42 23
        103 3 16 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4209 ordered_query2837
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1327_2032 :
    rowColumnCheck integerGrams directData pair1327 2032 = true := by
  apply row_decoded_column integerGrams directData pair1327 pair2032
    2032 pair_query2032.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1327 pair2032
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1327 pair2032
      23 62 45 52 0
      0 0 0 0
      pair_query1327.permutations pair_query2032.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1327 pair2032
        1327 2032 118 3 1 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1327 pair_query2032
        holo_map118 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 45 52 62
        1 1 8 25 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1586 ordered_query3546
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0345 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 52 45 62
        119 3 1 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1593 ordered_query3077
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 45 52 23
        119 3 16 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4199 ordered_query3507
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 52 45 23
        1 1 35 18 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4206 ordered_query3038
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1418 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1328_0791 :
    rowColumnCheck integerGrams directData pair1328 791 = true := by
  apply row_decoded_column integerGrams directData pair1328 pair0791
    791 pair_query0791.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1328 pair0791
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1328 pair0791
      23 63 12 65 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query1328.permutations pair_query0791.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1328 pair0791
        1328 791 114 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1328 pair_query0791
        holo_map114 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 12 65 63
        98 2 10 16 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1553 ordered_query4418
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 65 12 63
        16 1 8 6 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1606 ordered_query0867
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0326 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 12 65 23
        16 1 16 18 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4233 ordered_query4378
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0658 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 65 12 23
        98 2 7 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4286 ordered_query0827
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0197 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_1328_1287 :
    rowColumnCheck integerGrams directData pair1328 1287 = true := by
  apply row_decoded_column integerGrams directData pair1328 pair1287
    1287 pair_query1287.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1328 pair1287
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1328 pair1287
      23 63 22 66 0
      0 0 0 0
      pair_query1328.permutations pair_query1287.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1328 pair1287
        1328 1287 114 3 1 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1328 pair_query1287
        holo_map114 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 22 66 63
        96 2 20 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1563 ordered_query4485
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0576 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 66 22 63
        18 2 8 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1607 ordered_query1537
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 22 66 23
        18 2 16 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4243 ordered_query4445
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0467 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 66 22 23
        96 2 7 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4287 ordered_query1497
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0221 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1328_1328 :
    rowColumnCheck integerGrams directData pair1328 1328 = true := by
  apply row_decoded_column integerGrams directData pair1328 pair1328
    1328 pair_query1328.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1328 pair1328
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1328 pair1328
      23 63 23 63 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query1328.permutations pair_query1328.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1328 pair1328
        1328 1328 114 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query1328 pair_query1328
        holo_map114 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 23 63 63
        0 0 23 63 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1564 ordered_query4284
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1604 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 63 23 63
        114 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query1604 ordered_query1604
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 23 63 23
        114 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query4244 ordered_query4244
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 63 23 23
        0 0 63 23 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query4284 ordered_query1564
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4244 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_1328_1493 :
    rowColumnCheck integerGrams directData pair1328 1493 = true := by
  apply row_decoded_column integerGrams directData pair1328 pair1493
    1493 pair_query1493.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1328 pair1493
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1328 pair1493
      23 63 27 62 0
      0 0 0 0
      pair_query1328.permutations pair_query1493.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1328 pair1493
        1328 1493 114 3 1 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1328 pair_query1493
        holo_map114 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 27 62 63
        4 1 5 29 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1568 ordered_query4217
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 62 27 63
        118 3 1 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1603 ordered_query1872
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 27 62 23
        118 3 10 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4248 ordered_query4177
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 62 27 23
        4 1 39 15 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4283 ordered_query1832
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1575 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1328_1531 :
    rowColumnCheck integerGrams directData pair1328 1531 = true := by
  apply row_decoded_column integerGrams directData pair1328 pair1531
    1531 pair_query1531.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1328 pair1531
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1328 pair1531
      23 63 28 61 0
      0 0 0 0
      pair_query1328.permutations pair_query1531.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1328 pair1531
        1328 1531 114 3 1 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1328 pair_query1531
        holo_map114 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 28 61 63
        68 1 5 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1569 ordered_query4150
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 61 28 63
        54 3 1 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1602 ordered_query1939
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 28 61 23
        54 3 10 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4249 ordered_query4110
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 61 28 23
        68 1 39 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4282 ordered_query1899
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1575 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1328_1565 :
    rowColumnCheck integerGrams directData pair1328 1565 = true := by
  apply row_decoded_column integerGrams directData pair1328 pair1565
    1565 pair_query1565.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1328 pair1565
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1328 pair1565
      23 63 29 57 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query1328.permutations pair_query1565.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1328 pair1565
        1328 1565 114 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1328 pair_query1565
        holo_map114 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 29 57 63
        64 1 5 9 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1570 ordered_query3882
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 57 29 63
        50 2 1 7 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1598 ordered_query2006
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 29 57 23
        50 2 16 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4250 ordered_query3842
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0458 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 57 29 23
        64 1 19 15 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4278 ordered_query1966
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0775 (by decide +kernel))
  · exact scalar030_03

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1328_1810 :
    rowColumnCheck integerGrams directData pair1328 1810 = true := by
  apply row_decoded_column integerGrams directData pair1328 pair1810
    1810 pair_query1810.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1328 pair1810
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1328 pair1810
      23 63 36 64 0
      0 0 0 0
      pair_query1328.permutations pair_query1810.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1328 pair1810
        1328 1810 114 3 1 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1328 pair_query1810
        holo_map114 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 36 64 63
        66 2 20 16 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1577 ordered_query4351
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0576 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 64 36 63
        48 2 8 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1605 ordered_query2475
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 36 64 23
        48 2 16 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4257 ordered_query4311
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0467 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 64 36 23
        66 2 7 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4285 ordered_query2435
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0221 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1328_1990 :
    rowColumnCheck integerGrams directData pair1328 1990 = true := by
  apply row_decoded_column integerGrams directData pair1328 pair1990
    1990 pair_query1990.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1328 pair1990
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1328 pair1990
      23 63 43 55 0
      0 0 0 0
      pair_query1328.permutations pair_query1990.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1328 pair1990
        1328 1990 114 3 1 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1328 pair_query1990
        holo_map114 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 43 55 63
        99 3 1 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1584 ordered_query3748
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 55 43 63
        17 1 8 26 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1596 ordered_query2944
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0346 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 43 55 23
        17 1 36 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4264 ordered_query3708
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1458 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 55 43 23
        99 3 16 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4276 ordered_query2904
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1328_2033 :
    rowColumnCheck integerGrams directData pair1328 2033 = true := by
  apply row_decoded_column integerGrams directData pair1328 pair2033
    2033 pair_query2033.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1328 pair2033
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1328 pair2033
      23 63 45 53 0
      0 0 0 0
      pair_query1328.permutations pair_query2033.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1328 pair2033
        1328 2033 114 3 1 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1328 pair_query2033
        holo_map114 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 45 53 63
        1 1 8 26 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1586 ordered_query3614
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0346 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 53 45 63
        115 3 1 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1594 ordered_query3078
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 45 53 23
        115 3 16 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4266 ordered_query3574
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 53 45 23
        1 1 36 18 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4274 ordered_query3038
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1458 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1329_0066 :
    rowColumnCheck integerGrams directData pair1329 66 = true := by
  apply row_decoded_column integerGrams directData pair1329 pair0066
    66 pair_query0066.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1329 pair0066
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1329 pair0066
      23 64 0 66 0
      0 0 0 0
      pair_query1329.permutations pair_query0066.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1329 pair0066
        1329 66 48 2 8 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1329 pair_query0066
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 0 66 64
        34 1 10 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1541 ordered_query4486
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0439 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 66 0 64
        18 2 8 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1607 ordered_query0064
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 0 66 23
        18 2 17 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4288 ordered_query4445
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0495 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 66 0 23
        34 1 29 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4354 ordered_query0023
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1160 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1329_1001 :
    rowColumnCheck integerGrams directData pair1329 1001 = true := by
  apply row_decoded_column integerGrams directData pair1329 pair1001
    1001 pair_query1001.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1329 pair1001
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1329 pair1001
      23 64 16 65 (-184442809528552495319483134050)
      (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325)
      pair_query1329.permutations pair_query1001.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1329 pair1001
        1329 1001 48 2 8 9 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query1329 pair_query1001
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 16 65 64
        32 1 20 29 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query1557 ordered_query4419
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0829 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 65 16 64
        16 1 8 7 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query1606 ordered_query1136
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0327 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 16 65 23
        16 1 17 18 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query4304 ordered_query4378
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0698 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 65 16 23
        32 1 39 30 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query4353 ordered_query1095
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1590 (by decide +kernel))
  · exact scalar030_02

theorem coefficient_1329_1329 :
    rowColumnCheck integerGrams directData pair1329 1329 = true := by
  apply row_decoded_column integerGrams directData pair1329 pair1329
    1329 pair_query1329.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1329 pair1329
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1329 pair1329
      23 64 23 64 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query1329.permutations pair_query1329.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1329 pair1329
        1329 1329 48 2 8 8 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query1329 pair_query1329
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0120 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 23 64 64
        0 0 23 64 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query1564 ordered_query4352
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1605 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 64 23 64
        48 2 8 8 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query1605 ordered_query1605
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 23 64 23
        48 2 19 19 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query4311 ordered_query4311
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0551 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 64 23 23
        0 0 64 23 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query4352 ordered_query1564
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4311 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_1329_1602 :
    rowColumnCheck integerGrams directData pair1329 1602 = true := by
  apply row_decoded_column integerGrams directData pair1329 pair1602
    1602 pair_query1602.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1329 pair1602
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1329 pair1602
      23 64 30 57 0
      0 0 0 0
      pair_query1329.permutations pair_query1602.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1329 pair1602
        1329 1602 48 2 8 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1329 pair_query1602
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 30 57 64
        2 1 20 9 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1571 ordered_query3883
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0809 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 57 30 64
        50 2 1 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1598 ordered_query2074
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 30 57 23
        50 2 18 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4318 ordered_query3842
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0514 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 57 30 23
        2 1 19 30 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4345 ordered_query2033
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0790 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1329_1639 :
    rowColumnCheck integerGrams directData pair1329 1639 = true := by
  apply row_decoded_column integerGrams directData pair1329 pair1639
    1639 pair_query1639.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1329 pair1639
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1329 pair1639
      23 64 31 58 0
      0 0 0 0
      pair_query1329.permutations pair_query1639.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1329 pair1639
        1329 1639 48 2 8 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1329 pair_query1639
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 31 58 64
        10 2 20 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1572 ordered_query3950
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0567 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 58 31 64
        58 3 1 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1599 ordered_query2141
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 31 58 23
        58 3 12 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4319 ordered_query3909
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 58 31 23
        10 2 16 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4346 ordered_query2100
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0473 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1329_1675 :
    rowColumnCheck integerGrams directData pair1329 1675 = true := by
  apply row_decoded_column integerGrams directData pair1329 pair1675
    1675 pair_query1675.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1329 pair1675
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1329 pair1675
      23 64 32 59 0
      0 0 0 0
      pair_query1329.permutations pair_query1675.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1329 pair1675
        1329 1675 48 2 8 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1329 pair_query1675
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 32 59 64
        138 2 20 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1573 ordered_query4017
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0567 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 59 32 64
        186 3 1 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1600 ordered_query2208
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 32 59 23
        186 3 12 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4320 ordered_query3976
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 59 32 23
        138 2 16 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4347 ordered_query2167
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0473 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1329_1710 :
    rowColumnCheck integerGrams directData pair1329 1710 = true := by
  apply row_decoded_column integerGrams directData pair1329 pair1710
    1710 pair_query1710.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1329 pair1710
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1329 pair1710
      23 64 33 60 0
      0 0 0 0
      pair_query1329.permutations pair_query1710.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1329 pair1710
        1329 1710 48 2 8 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1329 pair_query1710
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 33 60 64
        130 2 20 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1574 ordered_query4084
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0567 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 60 33 64
        178 3 1 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1601 ordered_query2275
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 33 60 23
        178 3 12 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4321 ordered_query4043
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 60 33 23
        130 2 16 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4348 ordered_query2234
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0473 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1329_1744 :
    rowColumnCheck integerGrams directData pair1329 1744 = true := by
  apply row_decoded_column integerGrams directData pair1329 pair1744
    1744 pair_query1744.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1329 pair1744
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1329 pair1744
      23 64 34 61 0
      0 0 0 0
      pair_query1329.permutations pair_query1744.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1329 pair1744
        1329 1744 48 2 8 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1329 pair_query1744
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 34 61 64
        6 2 20 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1575 ordered_query4151
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0567 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 61 34 64
        54 3 1 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1602 ordered_query2342
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 34 61 23
        54 3 12 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4322 ordered_query4110
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 61 34 23
        6 2 16 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4349 ordered_query2301
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0473 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1329_1777 :
    rowColumnCheck integerGrams directData pair1329 1777 = true := by
  apply row_decoded_column integerGrams directData pair1329 pair1777
    1777 pair_query1777.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1329 pair1777
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1329 pair1777
      23 64 35 62 0
      0 0 0 0
      pair_query1329.permutations pair_query1777.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1329 pair1777
        1329 1777 48 2 8 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1329 pair_query1777
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 35 62 64
        70 2 20 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1576 ordered_query4218
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0567 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 62 35 64
        118 3 1 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1603 ordered_query2409
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 35 62 23
        118 3 12 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4323 ordered_query4177
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 62 35 23
        70 2 16 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4350 ordered_query2368
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0473 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1329_1809 :
    rowColumnCheck integerGrams directData pair1329 1809 = true := by
  apply row_decoded_column integerGrams directData pair1329 pair1809
    1809 pair_query1809.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1329 pair1809
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1329 pair1809
      23 64 36 63 0
      0 0 0 0
      pair_query1329.permutations pair_query1809.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1329 pair1809
        1329 1809 48 2 8 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1329 pair_query1809
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 36 63 64
        66 2 20 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1577 ordered_query4285
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0567 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 63 36 64
        114 3 1 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1604 ordered_query2476
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 36 63 23
        114 3 12 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4324 ordered_query4244
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 63 36 23
        66 2 16 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4351 ordered_query2435
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0473 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1329_1832 :
    rowColumnCheck integerGrams directData pair1329 1832 = true := by
  apply row_decoded_column integerGrams directData pair1329 pair1832
    1832 pair_query1832.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1329 pair1832
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1329 pair1832
      23 64 37 56 181455657647865285794310501300
      (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730)
      pair_query1329.permutations pair_query1832.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1329 pair1832
        1329 1832 48 2 8 11 14
        (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query1329 pair_query1832
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 37 56 64
        35 2 1 23 28
        1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query1578 ordered_query3816
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 56 37 64
        19 2 8 20 28
        1 (-1) 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query1597 ordered_query2543
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 37 56 23
        19 2 25 19 28
        (-1) 1 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query4325 ordered_query3775
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0719 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 56 37 23
        35 2 26 10 28
        (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query4344 ordered_query2502
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0738 (by decide +kernel))
  · exact scalar047_00

theorem coefficient_1329_2013 :
    rowColumnCheck integerGrams directData pair1329 2013 = true := by
  apply row_decoded_column integerGrams directData pair1329 pair2013
    2013 pair_query2013.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1329 pair2013
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1329 pair2013
      23 64 44 55 0
      0 0 0 0
      pair_query1329.permutations pair_query2013.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1329 pair2013
        1329 2013 48 2 8 12 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1329 pair_query2013
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 44 55 64
        33 2 8 22 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1585 ordered_query3749
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 55 44 64
        17 1 8 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1596 ordered_query3012
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0347 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 44 55 23
        17 1 37 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4332 ordered_query3708
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1498 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 55 44 23
        33 2 27 19 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4343 ordered_query2971
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0775 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1329_2034 :
    rowColumnCheck integerGrams directData pair1329 2034 = true := by
  apply row_decoded_column integerGrams directData pair1329 pair2034
    2034 pair_query2034.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1329 pair2034
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1329 pair2034
      23 64 45 54 0
      0 0 0 0
      pair_query1329.permutations pair_query2034.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1329 pair2034
        1329 2034 48 2 8 13 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1329 pair_query2034
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 45 54 64
        1 1 8 27 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1586 ordered_query3682
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0347 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 54 45 64
        49 2 8 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1595 ordered_query3079
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 45 54 23
        49 2 27 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4333 ordered_query3641
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0775 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 54 45 23
        1 1 37 18 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4342 ordered_query3038
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1498 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1329_2048 :
    rowColumnCheck integerGrams directData pair1329 2048 = true := by
  apply row_decoded_column integerGrams directData pair1329 pair2048
    2048 pair_query2048.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1329 pair2048
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1329 pair2048
      23 64 46 47 (-181455657647865285794310501300)
      34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675
      pair_query1329.permutations pair_query2048.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1329 pair2048
        1329 2048 48 2 8 10 14
        (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query1329 pair_query2048
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0122 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 46 47 64
        3 2 8 20 28
        1 1 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query1587 ordered_query3213
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 47 46 64
        51 2 1 23 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query1588 ordered_query3146
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 46 47 23
        51 2 26 10 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query4334 ordered_query3172
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0738 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 47 46 23
        3 2 25 19 28
        1 1 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query4335 ordered_query3105
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0719 (by decide +kernel))
  · exact scalar030_01

theorem coefficient_1330_0057 :
    rowColumnCheck integerGrams directData pair1330 57 = true := by
  apply row_decoded_column integerGrams directData pair1330 pair0057
    57 pair_query0057.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1330 pair0057
    23865452385123749400000000000 0 4
    ((-4375064988034342296894599400) + ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1330 pair0057
      23 65 0 57 (-4375064988034342296894599400)
      (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670)
      pair_query1330.permutations pair_query0057.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1330 pair0057
        1330 57 16 1 8 0 20
        1 1 (-4375064988034342296894599400) (-4375064988034342296894599400)
        _ _ IntegerQuarticData.holo1 pair_query1330 pair_query0057
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 0 57 65
        34 1 10 9 40
        1 1 (-35964312992178502628690843850) (-35964312992178502628690843850) IntegerQuarticData.mixed1
        ordered_query1541 ordered_query3884
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0409 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 57 0 65
        50 2 1 0 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query1598 ordered_query0065
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 0 57 23
        50 2 17 10 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query4355 ordered_query3842
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0486 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 57 0 23
        34 1 19 0 40
        1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1
        ordered_query4412 ordered_query0023
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0760 (by decide +kernel))
  · exact scalar057_05

theorem coefficient_1330_0124 :
    rowColumnCheck integerGrams directData pair1330 124 = true := by
  apply row_decoded_column integerGrams directData pair1330 pair0124
    124 pair_query0124.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1330 pair0124
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1330 pair0124
      23 65 1 58 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1330.permutations pair_query0124.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1330 pair0124
        1330 124 16 1 8 1 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1330 pair_query0124
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 1 58 65
        42 2 10 7 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1542 ordered_query3951
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 58 1 65
        58 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query1599 ordered_query0132
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 1 58 23
        58 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query4356 ordered_query3909
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 58 1 23
        42 2 16 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query4413 ordered_query0090
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0449 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1330_0190 :
    rowColumnCheck integerGrams directData pair1330 190 = true := by
  apply row_decoded_column integerGrams directData pair1330 pair0190
    190 pair_query0190.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1330 pair0190
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1330 pair0190
      23 65 2 59 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1330.permutations pair_query0190.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1330 pair0190
        1330 190 16 1 8 2 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1330 pair_query0190
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 2 59 65
        170 2 10 7 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1543 ordered_query4018
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 59 2 65
        186 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query1600 ordered_query0199
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 2 59 23
        186 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query4357 ordered_query3976
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 59 2 23
        170 2 16 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query4414 ordered_query0157
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0449 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1330_0255 :
    rowColumnCheck integerGrams directData pair1330 255 = true := by
  apply row_decoded_column integerGrams directData pair1330 pair0255
    255 pair_query0255.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1330 pair0255
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1330 pair0255
      23 65 3 60 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1330.permutations pair_query0255.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1330 pair0255
        1330 255 16 1 8 3 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1330 pair_query0255
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 3 60 65
        162 2 10 7 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1544 ordered_query4085
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 60 3 65
        178 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query1601 ordered_query0266
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 3 60 23
        178 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query4358 ordered_query4043
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 60 3 23
        162 2 16 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query4415 ordered_query0224
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0449 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1330_0319 :
    rowColumnCheck integerGrams directData pair1330 319 = true := by
  apply row_decoded_column integerGrams directData pair1330 pair0319
    319 pair_query0319.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1330 pair0319
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1330 pair0319
      23 65 4 61 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1330.permutations pair_query0319.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1330 pair0319
        1330 319 16 1 8 4 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1330 pair_query0319
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 4 61 65
        38 2 10 7 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1545 ordered_query4152
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 61 4 65
        54 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query1602 ordered_query0333
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 4 61 23
        54 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query4359 ordered_query4110
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 61 4 23
        38 2 16 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query4416 ordered_query0291
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0449 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1330_0562 :
    rowColumnCheck integerGrams directData pair1330 562 = true := by
  apply row_decoded_column integerGrams directData pair1330 pair0562
    562 pair_query0562.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1330 pair0562
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1330 pair0562
      23 65 8 62 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1330.permutations pair_query0562.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1330 pair0562
        1330 562 16 1 8 5 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1330 pair_query0562
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 8 62 65
        102 2 10 7 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1549 ordered_query4219
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 62 8 65
        118 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query1603 ordered_query0601
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 8 62 23
        118 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query4363 ordered_query4177
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 62 8 23
        102 2 16 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query4417 ordered_query0559
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0449 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1330_0789 :
    rowColumnCheck integerGrams directData pair1330 789 = true := by
  apply row_decoded_column integerGrams directData pair1330 pair0789
    789 pair_query0789.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1330 pair0789
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1330 pair0789
      23 65 12 63 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1330.permutations pair_query0789.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1330 pair0789
        1330 789 16 1 8 6 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1330 pair_query0789
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 12 63 65
        98 2 10 7 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1553 ordered_query4286
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 63 12 65
        114 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query1604 ordered_query0869
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 12 63 23
        114 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query4367 ordered_query4244
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 63 12 23
        98 2 16 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query4418 ordered_query0827
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0449 (by decide +kernel))
  · exact scalar057_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1330_1000 :
    rowColumnCheck integerGrams directData pair1330 1000 = true := by
  apply row_decoded_column integerGrams directData pair1330 pair1000
    1000 pair_query1000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1330 pair1000
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1330 pair1000
      23 65 16 64 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query1330.permutations pair_query1000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1330 pair1000
        1330 1000 16 1 8 7 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query1330 pair_query1000
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 16 64 65
        32 1 20 39 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query1557 ordered_query4353
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0839 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 64 16 65
        48 2 8 9 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query1605 ordered_query1137
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 16 64 23
        48 2 18 19 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query4371 ordered_query4311
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0523 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 64 16 23
        32 1 29 30 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query4419 ordered_query1095
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1190 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_1330_1330 :
    rowColumnCheck integerGrams directData pair1330 1330 = true := by
  apply row_decoded_column integerGrams directData pair1330 pair1330
    1330 pair_query1330.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1330 pair1330
    23865452385123749400000000000 16 4
    (216693743492077617554804555540 + ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1330 pair1330
      23 65 23 65 216693743492077617554804555540
      (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520)
      pair_query1330.permutations pair_query1330.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1330 pair1330
        1330 1330 16 1 8 8 20
        1 1 216693743492077617554804555540 216693743492077617554804555540
        _ _ IntegerQuarticData.holo1 pair_query1330 pair_query1330
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 23 65 65
        0 0 23 65 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query1564 ordered_query4420
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1606 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 65 23 65
        16 1 8 8 40
        1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1
        ordered_query1606 ordered_query1606
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0328 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 23 65 23
        16 1 18 18 40
        1 1 61196694236783576917137692000 61196694236783576917137692000 IntegerQuarticData.mixed1
        ordered_query4378 ordered_query4378
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0738 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 65 23 23
        0 0 65 23 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query4420 ordered_query1564
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4378 (by decide +kernel))
  · exact scalar057_06

theorem coefficient_1330_1611 :
    rowColumnCheck integerGrams directData pair1330 1611 = true := by
  apply row_decoded_column integerGrams directData pair1330 pair1611
    1611 pair_query1611.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1330 pair1611
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1330 pair1611
      23 65 30 66 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query1330.permutations pair_query1611.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1330 pair1611
        1330 1611 16 1 8 9 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query1330 pair_query1611
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 30 66 65
        2 1 20 39 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query1571 ordered_query4487
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0839 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 66 30 65
        18 2 8 9 28
        1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query1607 ordered_query2075
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 30 66 23
        18 2 18 19 28
        1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query4385 ordered_query4445
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0523 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 66 30 23
        2 1 29 30 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query4421 ordered_query2033
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1190 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_1330_1823 :
    rowColumnCheck integerGrams directData pair1330 1823 = true := by
  apply row_decoded_column integerGrams directData pair1330 pair1823
    1823 pair_query1823.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1330 pair1823
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1330 pair1823
      23 65 37 47 0
      0 0 0 0
      pair_query1330.permutations pair_query1823.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1330 pair1823
        1330 1823 16 1 8 10 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1330 pair_query1823
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 37 47 65
        35 2 1 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1578 ordered_query3214
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 47 37 65
        51 2 1 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1588 ordered_query2544
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 37 47 23
        51 2 25 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4392 ordered_query3172
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0710 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 47 37 23
        35 2 25 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4402 ordered_query2502
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0710 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1330_1853 :
    rowColumnCheck integerGrams directData pair1330 1853 = true := by
  apply row_decoded_column integerGrams directData pair1330 pair1853
    1853 pair_query1853.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1330 pair1853
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1330 pair1853
      23 65 38 48 0
      0 0 0 0
      pair_query1330.permutations pair_query1853.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1330 pair1853
        1330 1853 16 1 8 11 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1330 pair_query1853
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 38 48 65
        43 3 1 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1579 ordered_query3281
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 48 38 65
        59 3 1 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1589 ordered_query2611
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 38 48 23
        59 3 17 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4393 ordered_query3239
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 48 38 23
        43 3 17 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4403 ordered_query2569
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1330_1882 :
    rowColumnCheck integerGrams directData pair1330 1882 = true := by
  apply row_decoded_column integerGrams directData pair1330 pair1882
    1882 pair_query1882.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1330 pair1882
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1330 pair1882
      23 65 39 49 0
      0 0 0 0
      pair_query1330.permutations pair_query1882.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1330 pair1882
        1330 1882 16 1 8 12 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1330 pair_query1882
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 39 49 65
        171 3 1 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1580 ordered_query3348
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 49 39 65
        187 3 1 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1590 ordered_query2678
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 39 49 23
        187 3 17 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4394 ordered_query3306
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 49 39 23
        171 3 17 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4404 ordered_query2636
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1330_1910 :
    rowColumnCheck integerGrams directData pair1330 1910 = true := by
  apply row_decoded_column integerGrams directData pair1330 pair1910
    1910 pair_query1910.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1330 pair1910
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1330 pair1910
      23 65 40 50 0
      0 0 0 0
      pair_query1330.permutations pair_query1910.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1330 pair1910
        1330 1910 16 1 8 13 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1330 pair_query1910
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 40 50 65
        163 3 1 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1581 ordered_query3415
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 50 40 65
        179 3 1 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1591 ordered_query2745
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 40 50 23
        179 3 17 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4395 ordered_query3373
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 50 40 23
        163 3 17 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4405 ordered_query2703
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1330_1937 :
    rowColumnCheck integerGrams directData pair1330 1937 = true := by
  apply row_decoded_column integerGrams directData pair1330 pair1937
    1937 pair_query1937.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1330 pair1937
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1330 pair1937
      23 65 41 51 0
      0 0 0 0
      pair_query1330.permutations pair_query1937.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1330 pair1937
        1330 1937 16 1 8 14 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1330 pair_query1937
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 41 51 65
        39 3 1 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1582 ordered_query3482
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 51 41 65
        55 3 1 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1592 ordered_query2812
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 41 51 23
        55 3 17 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4396 ordered_query3440
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 51 41 23
        39 3 17 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4406 ordered_query2770
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1330_1963 :
    rowColumnCheck integerGrams directData pair1330 1963 = true := by
  apply row_decoded_column integerGrams directData pair1330 pair1963
    1963 pair_query1963.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1330 pair1963
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1330 pair1963
      23 65 42 52 0
      0 0 0 0
      pair_query1330.permutations pair_query1963.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1330 pair1963
        1330 1963 16 1 8 15 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1330 pair_query1963
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 42 52 65
        103 3 1 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1583 ordered_query3549
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 52 42 65
        119 3 1 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1593 ordered_query2879
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 42 52 23
        119 3 17 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4397 ordered_query3507
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 52 42 23
        103 3 17 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4407 ordered_query2837
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1330_1988 :
    rowColumnCheck integerGrams directData pair1330 1988 = true := by
  apply row_decoded_column integerGrams directData pair1330 pair1988
    1988 pair_query1988.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1330 pair1988
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1330 pair1988
      23 65 43 53 0
      0 0 0 0
      pair_query1330.permutations pair_query1988.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1330 pair1988
        1330 1988 16 1 8 16 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1330 pair_query1988
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 43 53 65
        99 3 1 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1584 ordered_query3616
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 53 43 65
        115 3 1 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1594 ordered_query2946
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 43 53 23
        115 3 17 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4398 ordered_query3574
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 53 43 23
        99 3 17 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4408 ordered_query2904
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1330_2012 :
    rowColumnCheck integerGrams directData pair1330 2012 = true := by
  apply row_decoded_column integerGrams directData pair1330 pair2012
    2012 pair_query2012.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1330 pair2012
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1330 pair2012
      23 65 44 54 0
      0 0 0 0
      pair_query1330.permutations pair_query2012.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1330 pair2012
        1330 2012 16 1 8 17 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1330 pair_query2012
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 44 54 65
        33 2 8 23 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1585 ordered_query3683
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 54 44 65
        49 2 8 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1595 ordered_query3013
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 44 54 23
        49 2 26 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4399 ordered_query3641
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0747 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 54 44 23
        33 2 26 19 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4409 ordered_query2971
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0747 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1330_2035 :
    rowColumnCheck integerGrams directData pair1330 2035 = true := by
  apply row_decoded_column integerGrams directData pair1330 pair2035
    2035 pair_query2035.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1330 pair2035
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1330 pair2035
      23 65 45 55 0
      0 0 0 0
      pair_query1330.permutations pair_query2035.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1330 pair2035
        1330 2035 16 1 8 18 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1330 pair_query2035
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 45 55 65
        1 1 8 28 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1586 ordered_query3750
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0348 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 55 45 65
        17 1 8 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1596 ordered_query3080
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0348 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 45 55 23
        17 1 38 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4400 ordered_query3708
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1538 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 55 45 23
        1 1 38 18 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4410 ordered_query3038
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1538 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1330_2057 :
    rowColumnCheck integerGrams directData pair1330 2057 = true := by
  apply row_decoded_column integerGrams directData pair1330 pair2057
    2057 pair_query2057.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1330 pair2057
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1330 pair2057
      23 65 46 56 0
      0 0 0 0
      pair_query1330.permutations pair_query2057.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1330 pair2057
        1330 2057 16 1 8 19 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1330 pair_query2057
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 46 56 65
        3 2 8 23 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1587 ordered_query3817
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 56 46 65
        19 2 8 23 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1597 ordered_query3147
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 46 56 23
        19 2 26 19 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4401 ordered_query3775
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0747 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 56 46 23
        3 2 26 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4411 ordered_query3105
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0747 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1331_0064 :
    rowColumnCheck integerGrams directData pair1331 64 = true := by
  apply row_decoded_column integerGrams directData pair1331 pair0064
    64 pair_query0064.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1331 pair0064
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1331 pair0064
      23 66 0 64 0
      0 0 0 0
      pair_query1331.permutations pair_query0064.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1331 pair0064
        1331 64 18 2 8 0 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1331 pair_query0064
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 0 64 66
        34 1 10 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1541 ordered_query4354
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0429 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 64 0 66
        48 2 8 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1605 ordered_query0066
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 0 64 23
        48 2 17 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4422 ordered_query4311
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0495 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 64 0 23
        34 1 39 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4486 ordered_query0023
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1560 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1331_0993 :
    rowColumnCheck integerGrams directData pair1331 993 = true := by
  apply row_decoded_column integerGrams directData pair1331 pair0993
    993 pair_query0993.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1331 pair0993
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1331 pair0993
      23 66 16 57 0
      0 0 0 0
      pair_query1331.permutations pair_query0993.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1331 pair0993
        1331 993 18 2 8 1 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1331 pair_query0993
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 16 57 66
        32 1 20 9 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1557 ordered_query3885
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0809 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 57 16 66
        50 2 1 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1598 ordered_query1138
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 16 57 23
        50 2 19 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4438 ordered_query3842
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0542 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 57 16 23
        32 1 19 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4479 ordered_query1095
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0790 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1331_1044 :
    rowColumnCheck integerGrams directData pair1331 1044 = true := by
  apply row_decoded_column integerGrams directData pair1331 pair1044
    1044 pair_query1044.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1331 pair1044
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1331 pair1044
      23 66 17 58 0
      0 0 0 0
      pair_query1331.permutations pair_query1044.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1331 pair1044
        1331 1044 18 2 8 2 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1331 pair_query1044
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 17 58 66
        40 2 20 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1558 ordered_query3952
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0567 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 58 17 66
        58 3 1 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1599 ordered_query1205
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 17 58 23
        58 3 13 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4439 ordered_query3909
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 58 17 23
        40 2 16 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4480 ordered_query1162
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0473 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1331_1094 :
    rowColumnCheck integerGrams directData pair1331 1094 = true := by
  apply row_decoded_column integerGrams directData pair1331 pair1094
    1094 pair_query1094.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1331 pair1094
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1331 pair1094
      23 66 18 59 0
      0 0 0 0
      pair_query1331.permutations pair_query1094.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1331 pair1094
        1331 1094 18 2 8 3 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1331 pair_query1094
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 18 59 66
        168 2 20 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1559 ordered_query4019
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0567 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 59 18 66
        186 3 1 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1600 ordered_query1272
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 18 59 23
        186 3 13 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4440 ordered_query3976
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 59 18 23
        168 2 16 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4481 ordered_query1229
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0473 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1331_1143 :
    rowColumnCheck integerGrams directData pair1331 1143 = true := by
  apply row_decoded_column integerGrams directData pair1331 pair1143
    1143 pair_query1143.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1331 pair1143
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1331 pair1143
      23 66 19 60 0
      0 0 0 0
      pair_query1331.permutations pair_query1143.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1331 pair1143
        1331 1143 18 2 8 4 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1331 pair_query1143
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 19 60 66
        160 2 20 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1560 ordered_query4086
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0567 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 60 19 66
        178 3 1 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1601 ordered_query1339
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 19 60 23
        178 3 13 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4441 ordered_query4043
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 60 19 23
        160 2 16 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4482 ordered_query1296
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0473 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1331_1191 :
    rowColumnCheck integerGrams directData pair1331 1191 = true := by
  apply row_decoded_column integerGrams directData pair1331 pair1191
    1191 pair_query1191.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1331 pair1191
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1331 pair1191
      23 66 20 61 0
      0 0 0 0
      pair_query1331.permutations pair_query1191.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1331 pair1191
        1331 1191 18 2 8 5 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1331 pair_query1191
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 20 61 66
        36 2 20 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1561 ordered_query4153
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0567 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 61 20 66
        54 3 1 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1602 ordered_query1406
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 20 61 23
        54 3 13 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4442 ordered_query4110
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 61 20 23
        36 2 16 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4483 ordered_query1363
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0473 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1331_1238 :
    rowColumnCheck integerGrams directData pair1331 1238 = true := by
  apply row_decoded_column integerGrams directData pair1331 pair1238
    1238 pair_query1238.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1331 pair1238
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1331 pair1238
      23 66 21 62 0
      0 0 0 0
      pair_query1331.permutations pair_query1238.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1331 pair1238
        1331 1238 18 2 8 6 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1331 pair_query1238
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 21 62 66
        100 2 20 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1562 ordered_query4220
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0567 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 62 21 66
        118 3 1 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1603 ordered_query1473
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 21 62 23
        118 3 13 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4443 ordered_query4177
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 62 21 23
        100 2 16 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4484 ordered_query1430
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0473 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1331_1284 :
    rowColumnCheck integerGrams directData pair1331 1284 = true := by
  apply row_decoded_column integerGrams directData pair1331 pair1284
    1284 pair_query1284.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1331 pair1284
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1331 pair1284
      23 66 22 63 0
      0 0 0 0
      pair_query1331.permutations pair_query1284.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1331 pair1284
        1331 1284 18 2 8 7 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1331 pair_query1284
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 22 63 66
        96 2 20 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1563 ordered_query4287
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0567 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 63 22 66
        114 3 1 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1604 ordered_query1540
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 22 63 23
        114 3 13 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4444 ordered_query4244
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 63 22 23
        96 2 16 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4485 ordered_query1497
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0473 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1331_1331 :
    rowColumnCheck integerGrams directData pair1331 1331 = true := by
  apply row_decoded_column integerGrams directData pair1331 pair1331
    1331 pair_query1331.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1331 pair1331
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1331 pair1331
      23 66 23 66 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query1331.permutations pair_query1331.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1331 pair1331
        1331 1331 18 2 8 8 14
        1 1 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query1331 pair_query1331
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0120 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 23 66 66
        0 0 23 66 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query1564 ordered_query4488
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1607 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 66 23 66
        18 2 8 8 28
        1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query1607 ordered_query1607
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 23 66 23
        18 2 19 19 28
        1 1 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query4445 ordered_query4445
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0551 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 66 23 23
        0 0 66 23 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query4488 ordered_query1564
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4445 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_1331_1610 :
    rowColumnCheck integerGrams directData pair1331 1610 = true := by
  apply row_decoded_column integerGrams directData pair1331 pair1610
    1610 pair_query1610.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1331 pair1610
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1331 pair1610
      23 66 30 65 (-184442809528552495319483134050)
      (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325)
      pair_query1331.permutations pair_query1610.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1331 pair1610
        1331 1610 18 2 8 9 14
        1 1 (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query1331 pair_query1610
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 30 65 66
        2 1 20 29 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query1571 ordered_query4421
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0829 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 65 30 66
        16 1 8 9 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query1606 ordered_query2076
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0329 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 30 65 23
        16 1 19 18 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query4452 ordered_query4378
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0778 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 65 30 23
        2 1 39 30 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query4487 ordered_query2033
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1590 (by decide +kernel))
  · exact scalar030_02

theorem coefficient_1331_1830 :
    rowColumnCheck integerGrams directData pair1331 1830 = true := by
  apply row_decoded_column integerGrams directData pair1331 pair1830
    1830 pair_query1830.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1331 pair1830
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1331 pair1830
      23 66 37 54 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query1331.permutations pair_query1830.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1331 pair1830
        1331 1830 18 2 8 11 14
        1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query1331 pair_query1830
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 37 54 66
        35 2 1 22 28
        1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query1578 ordered_query3684
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 54 37 66
        49 2 8 20 28
        (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query1595 ordered_query2545
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 37 54 23
        49 2 25 19 28
        (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query4459 ordered_query3641
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0719 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 54 37 23
        35 2 27 10 28
        (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query4476 ordered_query2502
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0766 (by decide +kernel))
  · exact scalar047_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1331_2005 :
    rowColumnCheck integerGrams directData pair1331 2005 = true := by
  apply row_decoded_column integerGrams directData pair1331 pair2005
    2005 pair_query2005.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1331 pair2005
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1331 pair2005
      23 66 44 47 181455657647865285794310501300
      (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675)
      pair_query1331.permutations pair_query2005.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1331 pair2005
        1331 2005 18 2 8 10 14
        1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query1331 pair_query2005
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0122 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 44 47 66
        33 2 8 20 28
        (-1) 1 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query1585 ordered_query3215
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 47 44 66
        51 2 1 22 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query1588 ordered_query3014
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 44 47 23
        51 2 27 10 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query4466 ordered_query3172
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0766 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 47 44 23
        33 2 25 19 28
        1 (-1) 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query4469 ordered_query2971
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0719 (by decide +kernel))
  · exact scalar030_00

theorem coefficient_1331_2036 :
    rowColumnCheck integerGrams directData pair1331 2036 = true := by
  apply row_decoded_column integerGrams directData pair1331 pair2036
    2036 pair_query2036.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1331 pair2036
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1331 pair2036
      23 66 45 56 0
      0 0 0 0
      pair_query1331.permutations pair_query2036.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1331 pair2036
        1331 2036 18 2 8 13 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1331 pair_query2036
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 45 56 66
        1 1 8 29 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1586 ordered_query3818
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0349 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 56 45 66
        19 2 8 22 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1597 ordered_query3081
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 45 56 23
        19 2 27 19 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4467 ordered_query3775
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0775 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 56 45 23
        1 1 39 18 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4478 ordered_query3038
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1578 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1331_2056 :
    rowColumnCheck integerGrams directData pair1331 2056 = true := by
  apply row_decoded_column integerGrams directData pair1331 pair2056
    2056 pair_query2056.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1331 pair2056
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1331 pair2056
      23 66 46 55 0
      0 0 0 0
      pair_query1331.permutations pair_query2056.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1331 pair2056
        1331 2056 18 2 8 12 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1331 pair_query2056
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 46 55 66
        3 2 8 22 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1587 ordered_query3751
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 55 46 66
        17 1 8 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1596 ordered_query3148
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0349 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 46 55 23
        17 1 39 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4468 ordered_query3708
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1578 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 55 46 23
        3 2 27 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4477 ordered_query3105
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0775 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
