/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First007/Proofs/ColumnBatches/Batch024
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First007/Proofs/ColumnBatches/Batch024.coefficient_0486_0486
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Entries007Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Entries007Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Ordered007Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Ordered009Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Ordered010Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Ordered011Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Ordered014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.MapsAndSupport020
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Pairs020Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Pairs020Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Pairs020Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Entries026Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.MapsAndSupport027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Pairs027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Pairs027Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Pairs034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Scalars036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.MapsAndSupport041
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Pairs041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Pairs041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Pairs041Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.MapsAndSupport052
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Pairs052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Pairs052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0486_0486 :
    rowColumnCheck integerGrams directData pair0486 486 = true := by
  apply row_decoded_column integerGrams directData pair0486 pair0486
    486 pair_query0486.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0486 pair0486
    23865452385123749400000000000 16 4
    (227743969439625515116029465312 + (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0486 pair0486
      7 45 7 45 227743969439625515116029465312
      13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552
      pair_query0486.permutations pair_query0486.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0486 pair0486
        486 486 167 4 0 0 3
        1 1 227743969439625515116029465312 227743969439625515116029465312
        _ _ IntegerQuarticData.holo4 pair_query0486 pair_query0486
        holo_map167 holo_dim4 holo_nums4
        entry_holo4_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 7 45 45
        0 0 7 45 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query0476 ordered_query3060
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0514 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 45 7 45
        167 4 0 0 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query0514 ordered_query0514
        mixed_map167 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 7 45 7
        167 4 5 5 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query3022 ordered_query3022
        mixed_map167 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 45 7 7
        0 0 45 7 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query3060 ordered_query0476
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3022 (by decide +kernel))
  · exact scalar036_04

theorem coefficient_0486_1432 :
    rowColumnCheck integerGrams directData pair0486 1432 = true := by
  apply row_decoded_column integerGrams directData pair0486 pair1432
    1432 pair_query1432.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0486 pair1432
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0486 pair1432
      7 45 26 41 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query0486.permutations pair_query1432.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0486 pair1432
        486 1432 167 4 0 1 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query0486 pair_query1432
        holo_map167 holo_dim4 holo_nums4
        entry_holo4_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 26 41 45
        38 2 4 5 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query0495 ordered_query2792
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 41 26 45
        129 2 2 6 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query0510 ordered_query1787
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 26 41 7
        129 2 15 11 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3041 ordered_query2754
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0431 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 41 26 7
        38 2 14 13 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3056 ordered_query1749
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0405 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_0486_1471 :
    rowColumnCheck integerGrams directData pair0486 1471 = true := by
  apply row_decoded_column integerGrams directData pair0486 pair1471
    1471 pair_query1471.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0486 pair1471
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0486 pair1471
      7 45 27 40 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query0486.permutations pair_query1471.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0486 pair1471
        486 1471 167 4 0 2 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query0486 pair_query1471
        holo_map167 holo_dim4 holo_nums4
        entry_holo4_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 27 40 45
        162 2 2 5 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query0496 ordered_query2725
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 40 27 45
        5 2 4 6 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query0509 ordered_query1854
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 27 40 7
        5 2 15 13 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3042 ordered_query2687
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0433 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 40 27 7
        162 2 14 11 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3055 ordered_query1816
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0403 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_0487_0487 :
    rowColumnCheck integerGrams directData pair0487 487 = true := by
  apply row_decoded_column integerGrams directData pair0487 pair0487
    487 pair_query0487.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0487 pair0487
    23865452385123749400000000000 16 4
    (227743969439625515116029465312 + (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0487 pair0487
      7 46 7 46 227743969439625515116029465312
      13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552
      pair_query0487.permutations pair_query0487.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0487 pair0487
        487 487 165 4 0 0 3
        1 1 227743969439625515116029465312 227743969439625515116029465312
        _ _ IntegerQuarticData.holo4 pair_query0487 pair_query0487
        holo_map165 holo_dim4 holo_nums4
        entry_holo4_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 7 46 46
        0 0 7 46 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query0476 ordered_query3128
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0515 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 46 7 46
        165 4 0 0 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query0515 ordered_query0515
        mixed_map165 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 7 46 7
        165 4 5 5 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query3089 ordered_query3089
        mixed_map165 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 46 7 7
        0 0 46 7 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query3128 ordered_query0476
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3089 (by decide +kernel))
  · exact scalar036_04

theorem coefficient_0487_1691 :
    rowColumnCheck integerGrams directData pair0487 1691 = true := by
  apply row_decoded_column integerGrams directData pair0487 pair1691
    1691 pair_query1691.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0487 pair1691
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0487 pair1691
      7 46 33 41 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query0487.permutations pair_query1691.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0487 pair1691
        487 1691 165 4 0 1 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query0487 pair_query1691
        holo_map165 holo_dim4 holo_nums4
        entry_holo4_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 33 41 46
        36 2 4 5 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query0502 ordered_query2793
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 41 33 46
        129 2 2 7 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query0510 ordered_query2257
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 33 41 7
        129 2 16 11 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3115 ordered_query2754
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0459 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 41 33 7
        36 2 14 13 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3123 ordered_query2218
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0405 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_0487_1723 :
    rowColumnCheck integerGrams directData pair0487 1723 = true := by
  apply row_decoded_column integerGrams directData pair0487 pair1723
    1723 pair_query1723.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0487 pair1723
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0487 pair1723
      7 46 34 40 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query0487.permutations pair_query1723.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0487 pair1723
        487 1723 165 4 0 2 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query0487 pair_query1723
        holo_map165 holo_dim4 holo_nums4
        entry_holo4_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 34 40 46
        160 2 2 5 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query0503 ordered_query2726
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 40 34 46
        5 2 4 7 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query0509 ordered_query2324
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 34 40 7
        5 2 16 13 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3116 ordered_query2687
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0461 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 40 34 7
        160 2 14 11 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3122 ordered_query2285
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0403 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_0488_0246 :
    rowColumnCheck integerGrams directData pair0488 246 = true := by
  apply row_decoded_column integerGrams directData pair0488 pair0246
    246 pair_query0246.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0488 pair0246
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0488 pair0246
      7 47 3 51 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query0488.permutations pair_query0246.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0488 pair0246
        488 246 149 3 2 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0488 pair_query0246
        holo_map149 holo_dim3 holo_nums3
        entry_holo3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 3 51 47
        4 1 13 18 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query0472 ordered_query3464
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0538 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 51 3 47
        145 2 2 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0520 ordered_query0248
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 3 51 7
        145 2 10 11 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3152 ordered_query3424
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0291 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 51 3 7
        4 1 8 3 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query3200 ordered_query0208
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0323 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_0488_0308 :
    rowColumnCheck integerGrams directData pair0488 308 = true := by
  apply row_decoded_column integerGrams directData pair0488 pair0308
    308 pair_query0308.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0488 pair0308
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0488 pair0308
      7 47 4 50 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query0488.permutations pair_query0308.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0488 pair0308
        488 308 149 3 2 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0488 pair_query0308
        holo_map149 holo_dim3 holo_nums3
        entry_holo3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 4 50 47
        128 1 11 18 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query0473 ordered_query3397
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0458 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 50 4 47
        21 2 4 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0519 ordered_query0315
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 4 50 7
        21 2 10 13 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3153 ordered_query3357
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0293 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 50 4 7
        128 1 8 1 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query3199 ordered_query0275
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0321 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_0488_0369 :
    rowColumnCheck integerGrams directData pair0488 369 = true := by
  apply row_decoded_column integerGrams directData pair0488 pair0369
    369 pair_query0369.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0488 pair0369
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0488 pair0369
      7 47 5 49 0
      0 0 0 0
      pair_query0488.permutations pair_query0369.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0488 pair0369
        488 369 149 3 2 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0488 pair_query0369
        holo_map149 holo_dim3 holo_nums3
        entry_holo3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 5 49 47
        136 1 31 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0474 ordered_query3330
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 49 5 47
        29 3 4 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0518 ordered_query0382
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 5 49 7
        29 3 7 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3154 ordered_query3290
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 49 5 7
        136 1 8 21 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3198 ordered_query0342
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0341 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0488_0429 :
    rowColumnCheck integerGrams directData pair0488 429 = true := by
  apply row_decoded_column integerGrams directData pair0488 pair0429
    429 pair_query0429.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0488 pair0429
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0488 pair0429
      7 47 6 48 0
      0 0 0 0
      pair_query0488.permutations pair_query0429.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0488 pair0429
        488 429 149 3 2 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0488 pair_query0429
        holo_map149 holo_dim3 holo_nums3
        entry_holo3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 6 48 47
        8 1 31 18 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0475 ordered_query3263
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 48 6 47
        157 3 4 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0517 ordered_query0449
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 6 48 7
        157 3 7 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3155 ordered_query3223
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 48 6 7
        8 1 8 21 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3197 ordered_query0409
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0341 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0488_0488 :
    rowColumnCheck integerGrams directData pair0488 488 = true := by
  apply row_decoded_column integerGrams directData pair0488 pair0488
    488 pair_query0488.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0488 pair0488
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0488 pair0488
      7 47 7 47 199164090613591000243996319670
      (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560)
      pair_query0488.permutations pair_query0488.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0488 pair0488
        488 488 149 3 2 2 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0488 pair_query0488
        holo_map149 holo_dim3 holo_nums3
        entry_holo3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 7 47 47
        0 0 7 47 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0476 ordered_query3196
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0516 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 47 7 47
        149 3 2 2 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query0516 ordered_query0516
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 7 47 7
        149 3 7 7 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query3156 ordered_query3156
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 47 7 7
        0 0 47 7 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3196 ordered_query0476
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3156 (by decide +kernel))
  · exact scalar036_03

theorem coefficient_0488_0724 :
    rowColumnCheck integerGrams directData pair0488 724 = true := by
  apply row_decoded_column integerGrams directData pair0488 pair0724
    724 pair_query0724.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0488 pair0724
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0488 pair0724
      7 47 11 53 0
      0 0 0 0
      pair_query0488.permutations pair_query0724.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0488 pair0724
        488 724 149 3 2 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0488 pair_query0724
        holo_map149 holo_dim3 holo_nums3
        entry_holo3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 11 53 47
        64 1 33 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0480 ordered_query3598
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1338 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 53 11 47
        213 3 5 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0522 ordered_query0784
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 11 53 7
        213 3 7 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3160 ordered_query3558
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 53 11 7
        64 1 8 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3202 ordered_query0744
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0343 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0488_0937 :
    rowColumnCheck integerGrams directData pair0488 937 = true := by
  apply row_decoded_column integerGrams directData pair0488 pair0937
    937 pair_query0937.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0488 pair0937
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0488 pair0937
      7 47 15 52 0
      0 0 0 0
      pair_query0488.permutations pair_query0937.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0488 pair0937
        488 937 149 3 2 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0488 pair_query0937
        holo_map149 holo_dim3 holo_nums3
        entry_holo3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 15 52 47
        68 1 23 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0484 ordered_query3531
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0938 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 52 15 47
        209 3 6 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0521 ordered_query1052
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 15 52 7
        209 3 7 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3164 ordered_query3491
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 52 15 7
        68 1 8 33 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3201 ordered_query1012
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0353 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0488_1921 :
    rowColumnCheck integerGrams directData pair0488 1921 = true := by
  apply row_decoded_column integerGrams directData pair0488 pair1921
    1921 pair_query1921.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0488 pair1921
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0488 pair1921
      7 47 40 61 0
      0 0 0 0
      pair_query0488.permutations pair_query1921.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0488 pair1921
        488 1921 149 3 2 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0488 pair_query1921
        holo_map149 holo_dim3 holo_nums3
        entry_holo3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 40 61 47
        5 2 4 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0509 ordered_query4134
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 61 40 47
        144 2 2 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0530 ordered_query2727
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 40 61 7
        144 2 20 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3189 ordered_query4094
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0571 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 61 40 7
        5 2 20 13 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3210 ordered_query2687
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0573 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0488_1946 :
    rowColumnCheck integerGrams directData pair0488 1946 = true := by
  apply row_decoded_column integerGrams directData pair0488 pair1946
    1946 pair_query1946.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0488 pair1946
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0488 pair1946
      7 47 41 60 0
      0 0 0 0
      pair_query0488.permutations pair_query1946.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0488 pair1946
        488 1946 149 3 2 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0488 pair_query1946
        holo_map149 holo_dim3 holo_nums3
        entry_holo3_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 41 60 47
        129 2 2 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0510 ordered_query4067
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 60 41 47
        20 2 4 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0529 ordered_query2794
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 41 60 7
        20 2 20 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3190 ordered_query4027
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0573 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 60 41 7
        129 2 20 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3209 ordered_query2754
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0571 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0489_0182 :
    rowColumnCheck integerGrams directData pair0489 182 = true := by
  apply row_decoded_column integerGrams directData pair0489 pair0182
    182 pair_query0182.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0489 pair0182
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0489 pair0182
      7 48 2 51 0
      0 0 0 0
      pair_query0489.permutations pair_query0182.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0489 pair0182
        489 182 157 3 4 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0489 pair_query0182
        holo_map157 holo_dim3 holo_nums3
        entry_holo3_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 2 51 48
        12 2 19 15 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0471 ordered_query3465
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0547 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 51 2 48
        145 2 2 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0520 ordered_query0182
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 2 51 7
        145 2 19 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3218 ordered_query3424
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0543 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 51 2 7
        12 2 6 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3267 ordered_query0141
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0176 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0489_0307 :
    rowColumnCheck integerGrams directData pair0489 307 = true := by
  apply row_decoded_column integerGrams directData pair0489 pair0307
    307 pair_query0307.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0489 pair0307
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0489 pair0307
      7 48 4 49 0
      0 0 0 0
      pair_query0489.permutations pair_query0307.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0489 pair0307
        489 307 157 3 4 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0489 pair_query0307
        holo_map157 holo_dim3 holo_nums3
        entry_holo3_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 4 49 48
        128 1 11 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0473 ordered_query3331
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0468 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 49 4 48
        29 3 4 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0518 ordered_query0316
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 4 49 7
        29 3 8 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3220 ordered_query3290
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 49 4 7
        128 1 38 1 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3265 ordered_query0275
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1521 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0489_0370 :
    rowColumnCheck integerGrams directData pair0489 370 = true := by
  apply row_decoded_column integerGrams directData pair0489 pair0370
    370 pair_query0370.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0489 pair0370
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0489 pair0370
      7 48 5 50 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query0489.permutations pair_query0370.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0489 pair0370
        489 370 157 3 4 3 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query0489 pair_query0370
        holo_map157 holo_dim3 holo_nums3
        entry_holo3_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 5 50 48
        136 1 31 38 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query0474 ordered_query3398
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 50 5 48
        21 2 4 2 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query0519 ordered_query0383
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 5 50 7
        21 2 11 13 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3221 ordered_query3357
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0321 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 50 5 7
        136 1 28 21 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3266 ordered_query0342
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1141 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_0489_0428 :
    rowColumnCheck integerGrams directData pair0489 428 = true := by
  apply row_decoded_column integerGrams directData pair0489 pair0428
    428 pair_query0428.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0489 pair0428
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0489 pair0428
      7 48 6 47 0
      0 0 0 0
      pair_query0489.permutations pair_query0428.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0489 pair0428
        489 428 157 3 4 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0489 pair_query0428
        holo_map157 holo_dim3 holo_nums3
        entry_holo3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 6 47 48
        8 1 31 8 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0475 ordered_query3197
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 47 6 48
        149 3 2 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0516 ordered_query0450
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 6 47 7
        149 3 10 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3222 ordered_query3156
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 47 6 7
        8 1 18 21 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3263 ordered_query0409
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0741 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
