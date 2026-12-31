/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First019/ColumnBatches/Batch001
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First019/ColumnBatches/Batch001.coefficient_1126_1261
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Entries019Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Entries019Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.MapsAndSupport020
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Pairs020Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Pairs020Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Pairs020Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.MapsAndSupport021
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Pairs021Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Pairs021Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Pairs021Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.MapsAndSupport022
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Pairs022Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Pairs022Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Entries026Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Entries034Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Scalars036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.MapsAndSupport040
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Entries043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Entries043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part04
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.MapsAndSupport050
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Pairs050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Pairs050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.MapsAndSupport054
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.MapsAndSupport055
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Pairs055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Pairs055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Pairs055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Entries060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Entries061Part01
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

theorem coefficient_1126_1261 :
    rowColumnCheck integerGrams directData pair1126 1261 = true := by
  apply row_decoded_column integerGrams directData pair1126 pair1261
    1261 pair_query1261.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1126 pair1261
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1126 pair1261
      19 43 22 40 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1126.permutations pair_query1261.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1126 pair1261
        1126 1261 195 4 1 2 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1126 pair_query1261
        holo_map195 holo_dim4 holo_nums4
        entry_holo4_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 22 40 43
        192 2 2 5 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1295 ordered_query2723
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 40 22 43
        3 2 4 7 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1313 ordered_query1517
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 22 40 19
        3 2 16 13 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2903 ordered_query2699
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0461 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 40 22 19
        192 2 14 11 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2921 ordered_query1493
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0403 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_1127_0040 :
    rowColumnCheck integerGrams directData pair1127 40 = true := by
  apply row_decoded_column integerGrams directData pair1127 pair0040
    40 pair_query0040.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1127 pair0040
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1127 pair0040
      19 44 0 40 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query1127.permutations pair_query0040.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1127 pair0040
        1127 40 129 2 5 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query1127 pair_query0040
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 0 40 44
        130 2 17 5 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query1273 ordered_query2724
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0481 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 40 0 44
        3 2 4 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query1313 ordered_query0044
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 0 40 19
        3 2 17 13 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query2948 ordered_query2699
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0489 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 40 0 19
        130 2 14 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query2988 ordered_query0019
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0392 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_1127_0105 :
    rowColumnCheck integerGrams directData pair1127 105 = true := by
  apply row_decoded_column integerGrams directData pair1127 pair0105
    105 pair_query0105.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1127 pair0105
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1127 pair0105
      19 44 1 39 0
      0 0 0 0
      pair_query1127.permutations pair_query0105.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1127 pair0105
        1127 105 129 2 5 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1127 pair_query0105
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 1 39 44
        138 2 19 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1274 ordered_query2657
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0537 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 39 1 44
        11 3 4 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1312 ordered_query0111
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 1 39 19
        11 3 11 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2949 ordered_query2632
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0207 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 39 1 19
        138 2 14 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2987 ordered_query0086
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0400 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1127_0169 :
    rowColumnCheck integerGrams directData pair1127 169 = true := by
  apply row_decoded_column integerGrams directData pair1127 pair0169
    169 pair_query0169.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1127 pair0169
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1127 pair0169
      19 44 2 38 0
      0 0 0 0
      pair_query1127.permutations pair_query0169.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1127 pair0169
        1127 169 129 2 5 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1127 pair_query0169
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 2 38 44
        10 2 19 5 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1275 ordered_query2590
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0537 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 38 2 44
        139 3 4 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1311 ordered_query0178
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 2 38 19
        139 3 11 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2950 ordered_query2565
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0207 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 38 2 19
        10 2 14 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2986 ordered_query0153
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0400 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1127_0232 :
    rowColumnCheck integerGrams directData pair1127 232 = true := by
  apply row_decoded_column integerGrams directData pair1127 pair0232
    232 pair_query0232.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1127 pair0232
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1127 pair0232
      19 44 3 37 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query1127.permutations pair_query0232.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1127 pair0232
        1127 232 129 2 5 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query1127 pair_query0232
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 3 37 44
        2 1 13 7 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1276 ordered_query2523
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0527 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 37 3 44
        131 3 2 0 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1310 ordered_query0245
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 3 37 19
        131 3 11 7 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2951 ordered_query2498
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0205 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 37 3 19
        2 1 17 3 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2985 ordered_query0220
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0683 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_1127_0482 :
    rowColumnCheck integerGrams directData pair1127 482 = true := by
  apply row_decoded_column integerGrams directData pair1127 pair0482
    482 pair_query0482.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1127 pair0482
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1127 pair0482
      19 44 7 41 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1127.permutations pair_query0482.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1127 pair0482
        1127 482 129 2 5 2 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1127 pair_query0482
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 7 41 44
        6 2 13 5 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1280 ordered_query2791
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0369 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 41 7 44
        135 4 1 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1314 ordered_query0513
        mixed_map135 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 7 41 19
        135 4 5 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2955 ordered_query2766
        mixed_map135 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 41 7 19
        6 2 14 4 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2989 ordered_query0488
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0396 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1127_0713 :
    rowColumnCheck integerGrams directData pair1127 713 = true := by
  apply row_decoded_column integerGrams directData pair1127 pair0713
    713 pair_query0713.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1127 pair0713
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1127 pair0713
      19 44 11 42 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1127.permutations pair_query0713.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1127 pair0713
        1127 713 129 2 5 3 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1127 pair_query0713
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 11 42 44
        70 2 13 5 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1284 ordered_query2858
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0369 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 42 11 44
        199 4 1 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1315 ordered_query0781
        mixed_map199 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 11 42 19
        199 4 5 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2959 ordered_query2833
        mixed_map199 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 42 11 19
        70 2 14 4 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2990 ordered_query0756
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0396 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1127_0928 :
    rowColumnCheck integerGrams directData pair1127 928 = true := by
  apply row_decoded_column integerGrams directData pair1127 pair0928
    928 pair_query0928.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1127 pair0928
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1127 pair0928
      19 44 15 43 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1127.permutations pair_query0928.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1127 pair0928
        1127 928 129 2 5 4 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1127 pair_query0928
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 15 43 44
        66 2 13 5 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1288 ordered_query2925
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0369 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 43 15 44
        195 4 1 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1316 ordered_query1049
        mixed_map195 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 15 43 19
        195 4 5 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2963 ordered_query2900
        mixed_map195 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 43 15 19
        66 2 14 4 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2991 ordered_query1024
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0396 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1127_1127 :
    rowColumnCheck integerGrams directData pair1127 1127 = true := by
  apply row_decoded_column integerGrams directData pair1127 pair1127
    1127 pair_query1127.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1127 pair1127
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1127 pair1127
      19 44 19 44 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query1127.permutations pair_query1127.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1127 pair1127
        1127 1127 129 2 5 5 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query1127 pair_query1127
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 19 44 44
        0 0 19 44 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query1292 ordered_query2992
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 44 19 44
        129 2 5 5 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query1317 ordered_query1317
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 19 44 19
        129 2 14 14 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query2967 ordered_query2967
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0406 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 44 19 19
        0 0 44 19 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query2992 ordered_query1292
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2967 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_1127_1436 :
    rowColumnCheck integerGrams directData pair1127 1436 = true := by
  apply row_decoded_column integerGrams directData pair1127 pair1436
    1436 pair_query1436.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1127 pair1436
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1127 pair1436
      19 44 26 45 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1127.permutations pair_query1436.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1127 pair1436
        1127 1436 129 2 5 6 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1127 pair_query1436
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 26 45 44
        32 1 33 27 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1299 ordered_query3059
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1347 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 45 26 44
        161 3 6 5 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1318 ordered_query1786
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 26 45 19
        161 3 13 12 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2974 ordered_query3034
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 45 26 19
        32 1 37 23 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2993 ordered_query1761
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1503 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1127_1696 :
    rowColumnCheck integerGrams directData pair1127 1696 = true := by
  apply row_decoded_column integerGrams directData pair1127 pair1696
    1696 pair_query1696.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1127 pair1696
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1127 pair1696
      19 44 33 46 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1127.permutations pair_query1696.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1127 pair1696
        1127 1696 129 2 5 7 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1127 pair_query1696
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 33 46 44
        34 1 23 37 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1306 ordered_query3126
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0957 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 46 33 44
        163 3 5 6 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1319 ordered_query2255
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0096 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 33 46 19
        163 3 12 13 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2981 ordered_query3101
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 46 33 19
        34 1 27 33 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2994 ordered_query2230
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1113 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1127_2081 :
    rowColumnCheck integerGrams directData pair1127 2081 = true := by
  apply row_decoded_column integerGrams directData pair1127 pair2081
    2081 pair_query2081.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1127 pair2081
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1127 pair2081
      19 44 47 60 0
      0 0 0 0
      pair_query1127.permutations pair_query2081.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1127 pair2081
        1127 2081 129 2 5 10 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1127 pair_query2081
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 47 60 44
        147 3 2 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1320 ordered_query4064
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 60 47 44
        18 2 4 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1333 ordered_query3193
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 47 60 19
        18 2 25 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2995 ordered_query4039
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0713 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 60 47 19
        147 3 15 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3008 ordered_query3168
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0277 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1127_2099 :
    rowColumnCheck integerGrams directData pair1127 2099 = true := by
  apply row_decoded_column integerGrams directData pair1127 pair2099
    2099 pair_query2099.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1127 pair2099
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1127 pair2099
      19 44 48 59 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1127.permutations pair_query2099.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1127 pair2099
        1127 2099 129 2 5 13 14
        1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1127 pair_query2099
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 48 59 44
        155 3 4 16 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1321 ordered_query3997
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 59 48 44
        26 3 4 14 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1332 ordered_query3260
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 48 59 19
        26 3 17 9 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2996 ordered_query3972
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0315 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 59 48 19
        155 3 15 9 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3007 ordered_query3235
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0279 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1127_2116 :
    rowColumnCheck integerGrams directData pair1127 2116 = true := by
  apply row_decoded_column integerGrams directData pair1127 pair2116
    2116 pair_query2116.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1127 pair2116
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1127 pair2116
      19 44 49 58 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1127.permutations pair_query2116.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1127 pair2116
        1127 2116 129 2 5 12 14
        1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1127 pair_query2116
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 49 58 44
        27 3 4 16 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1322 ordered_query3930
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 58 49 44
        154 3 4 14 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1331 ordered_query3327
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 49 58 19
        154 3 17 9 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2997 ordered_query3905
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0315 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 58 49 19
        27 3 15 9 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3006 ordered_query3302
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0279 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1127_2132 :
    rowColumnCheck integerGrams directData pair1127 2132 = true := by
  apply row_decoded_column integerGrams directData pair1127 pair2132
    2132 pair_query2132.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1127 pair2132
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1127 pair2132
      19 44 50 57 0
      0 0 0 0
      pair_query1127.permutations pair_query2132.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1127 pair2132
        1127 2132 129 2 5 11 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1127 pair_query2132
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 50 57 44
        19 2 4 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1323 ordered_query3863
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 57 50 44
        146 3 2 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1330 ordered_query3394
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 50 57 19
        146 3 17 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2998 ordered_query3838
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0313 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 57 50 19
        19 2 21 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3005 ordered_query3369
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0601 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1128_0241 :
    rowColumnCheck integerGrams directData pair1128 241 = true := by
  apply row_decoded_column integerGrams directData pair1128 pair0241
    241 pair_query0241.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1128 pair0241
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1128 pair0241
      19 45 3 46 0
      0 0 0 0
      pair_query1128.permutations pair_query0241.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1128 pair0241
        1128 241 161 3 6 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1128 pair_query0241
        holo_map161 holo_dim3 holo_nums3
        entry_holo3_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 3 46 45
        2 1 13 37 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1276 ordered_query3127
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0557 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 46 3 45
        163 3 5 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1319 ordered_query0246
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0090 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 3 46 19
        163 3 11 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3018 ordered_query3101
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0211 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 46 3 19
        2 1 27 3 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3061 ordered_query0220
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1083 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1128_1128 :
    rowColumnCheck integerGrams directData pair1128 1128 = true := by
  apply row_decoded_column integerGrams directData pair1128 pair1128
    1128 pair_query1128.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1128 pair1128
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1128 pair1128
      19 45 19 45 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1128.permutations pair_query1128.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1128 pair1128
        1128 1128 161 3 6 6 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1128 pair_query1128
        holo_map161 holo_dim3 holo_nums3
        entry_holo3_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 19 45 45
        0 0 19 45 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1292 ordered_query3060
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 45 19 45
        161 3 6 6 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1318 ordered_query1318
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 19 45 19
        161 3 12 12 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3034 ordered_query3034
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 45 19 19
        0 0 45 19 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3060 ordered_query1292
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3034 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1128_1435 :
    rowColumnCheck integerGrams directData pair1128 1435 = true := by
  apply row_decoded_column integerGrams directData pair1128 pair1435
    1435 pair_query1435.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1128 pair1435
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1128 pair1435
      19 45 26 44 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query1128.permutations pair_query1435.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1128 pair1435
        1128 1435 161 3 6 5 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1128 pair_query1435
        holo_map161 holo_dim3 holo_nums3
        entry_holo3_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 26 44 45
        32 1 33 37 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1299 ordered_query2993
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1357 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 44 26 45
        129 2 5 6 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1317 ordered_query1787
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 26 44 19
        129 2 15 14 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3041 ordered_query2967
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0434 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 44 26 19
        32 1 27 23 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3059 ordered_query1761
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1103 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_1128_1585 :
    rowColumnCheck integerGrams directData pair1128 1585 = true := by
  apply row_decoded_column integerGrams directData pair1128 pair1585
    1585 pair_query1585.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1128 pair1585
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1128 pair1585
      19 45 30 40 0
      0 0 0 0
      pair_query1128.permutations pair_query1585.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1128 pair1585
        1128 1585 161 3 6 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1128 pair_query1585
        holo_map161 holo_dim3 holo_nums3
        entry_holo3_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 30 40 45
        162 2 21 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1303 ordered_query2725
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0593 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 40 30 45
        3 2 4 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1313 ordered_query2055
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 30 40 19
        3 2 18 13 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3045 ordered_query2699
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0517 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 40 30 19
        162 2 14 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3055 ordered_query2029
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0416 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1128_1620 :
    rowColumnCheck integerGrams directData pair1128 1620 = true := by
  apply row_decoded_column integerGrams directData pair1128 pair1620
    1620 pair_query1620.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1128 pair1620
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1128 pair1620
      19 45 31 39 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1128.permutations pair_query1620.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1128 pair1620
        1128 1620 161 3 6 4 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1128 pair_query1620
        holo_map161 holo_dim3 holo_nums3
        entry_holo3_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 31 39 45
        170 2 23 5 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1304 ordered_query2658
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0649 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 39 31 45
        11 3 4 6 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1312 ordered_query2122
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 31 39 19
        11 3 12 9 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3046 ordered_query2632
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 39 31 19
        170 2 14 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3054 ordered_query2096
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0418 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1128_1654 :
    rowColumnCheck integerGrams directData pair1128 1654 = true := by
  apply row_decoded_column integerGrams directData pair1128 pair1654
    1654 pair_query1654.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1128 pair1654
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1128 pair1654
      19 45 32 38 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1128.permutations pair_query1654.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1128 pair1654
        1128 1654 161 3 6 3 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1128 pair_query1654
        holo_map161 holo_dim3 holo_nums3
        entry_holo3_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 32 38 45
        42 2 23 5 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1305 ordered_query2591
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0649 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 38 32 45
        139 3 4 6 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1311 ordered_query2189
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 32 38 19
        139 3 12 9 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3047 ordered_query2565
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 38 32 19
        42 2 14 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3053 ordered_query2163
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0418 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1128_1687 :
    rowColumnCheck integerGrams directData pair1128 1687 = true := by
  apply row_decoded_column integerGrams directData pair1128 pair1687
    1687 pair_query1687.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1128 pair1687
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1128 pair1687
      19 45 33 37 0
      0 0 0 0
      pair_query1128.permutations pair_query1687.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1128 pair1687
        1128 1687 161 3 6 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1128 pair_query1687
        holo_map161 holo_dim3 holo_nums3
        entry_holo3_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 33 37 45
        34 1 23 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1306 ordered_query2524
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0927 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 37 33 45
        131 3 2 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1310 ordered_query2256
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 33 37 19
        131 3 12 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3048 ordered_query2498
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0223 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 37 33 19
        34 1 17 33 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3052 ordered_query2230
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0713 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1128_2141 :
    rowColumnCheck integerGrams directData pair1128 2141 = true := by
  apply row_decoded_column integerGrams directData pair1128 pair2141
    2141 pair_query2141.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1128 pair2141
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1128 pair2141
      19 45 50 66 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1128.permutations pair_query2141.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1128 pair2141
        1128 2141 161 3 6 7 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1128 pair_query2141
        holo_map161 holo_dim3 holo_nums3
        entry_holo3_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 50 66 45
        19 2 4 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1323 ordered_query4467
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 66 50 45
        178 3 5 14 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1339 ordered_query3395
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 50 66 19
        178 3 17 13 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3065 ordered_query4441
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0319 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 66 50 19
        19 2 22 13 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3081 ordered_query3369
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0629 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1128_2216 :
    rowColumnCheck integerGrams directData pair1128 2216 = true := by
  apply row_decoded_column integerGrams directData pair1128 pair2216
    2216 pair_query2216.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1128 pair2216
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1128 pair2216
      19 45 56 60 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query1128.permutations pair_query2216.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1128 pair2216
        1128 2216 161 3 6 8 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1128 pair_query2216
        holo_map161 holo_dim3 holo_nums3
        entry_holo3_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 56 60 45
        179 3 5 16 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1329 ordered_query4065
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0106 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 60 56 45
        18 2 4 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1333 ordered_query3797
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 56 60 19
        18 2 26 13 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3071 ordered_query4039
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0741 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 60 56 19
        179 3 15 13 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3075 ordered_query3771
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0283 (by decide +kernel))
  · exact scalar056_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1129_0240 :
    rowColumnCheck integerGrams directData pair1129 240 = true := by
  apply row_decoded_column integerGrams directData pair1129 pair0240
    240 pair_query0240.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1129 pair0240
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1129 pair0240
      19 46 3 45 0
      0 0 0 0
      pair_query1129.permutations pair_query0240.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1129 pair0240
        1129 240 163 3 5 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1129 pair_query0240
        holo_map163 holo_dim3 holo_nums3
        entry_holo3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 3 45 46
        2 1 13 27 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1276 ordered_query3061
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0547 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 45 3 46
        161 3 6 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1318 ordered_query0247
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0108 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 3 45 19
        161 3 11 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3085 ordered_query3034
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0210 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 45 3 19
        2 1 37 3 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3127 ordered_query0220
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1483 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1129_1129 :
    rowColumnCheck integerGrams directData pair1129 1129 = true := by
  apply row_decoded_column integerGrams directData pair1129 pair1129
    1129 pair_query1129.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1129 pair1129
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1129 pair1129
      19 46 19 46 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1129.permutations pair_query1129.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1129 pair1129
        1129 1129 163 3 5 5 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1129 pair_query1129
        holo_map163 holo_dim3 holo_nums3
        entry_holo3_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 19 46 46
        0 0 19 46 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1292 ordered_query3128
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1319 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 46 19 46
        163 3 5 5 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1319 ordered_query1319
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0095 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 19 46 19
        163 3 13 13 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3101 ordered_query3101
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 46 19 19
        0 0 46 19 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3128 ordered_query1292
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3101 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1129_1305 :
    rowColumnCheck integerGrams directData pair1129 1305 = true := by
  apply row_decoded_column integerGrams directData pair1129 pair1305
    1305 pair_query1305.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1129 pair1305
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1129 pair1305
      19 46 23 40 0
      0 0 0 0
      pair_query1129.permutations pair_query1305.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1129 pair1305
        1129 1305 163 3 5 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1129 pair_query1305
        holo_map163 holo_dim3 holo_nums3
        entry_holo3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 23 40 46
        160 2 25 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1296 ordered_query2726
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0705 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 40 23 46
        3 2 4 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1313 ordered_query1587
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0120 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 23 40 19
        3 2 19 13 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3105 ordered_query2699
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0545 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 40 23 19
        160 2 14 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3122 ordered_query1560
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0412 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1129_1347 :
    rowColumnCheck integerGrams directData pair1129 1347 = true := by
  apply row_decoded_column integerGrams directData pair1129 pair1347
    1347 pair_query1347.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1129 pair1347
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1129 pair1347
      19 46 24 39 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1129.permutations pair_query1347.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1129 pair1347
        1129 1347 163 3 5 4 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1129 pair_query1347
        holo_map163 holo_dim3 holo_nums3
        entry_holo3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 24 39 46
        168 2 27 5 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1297 ordered_query2659
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0761 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 39 24 46
        11 3 4 5 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1312 ordered_query1654
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 24 39 19
        11 3 13 9 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3106 ordered_query2632
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0243 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 39 24 19
        168 2 14 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3121 ordered_query1627
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0414 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1129_1388 :
    rowColumnCheck integerGrams directData pair1129 1388 = true := by
  apply row_decoded_column integerGrams directData pair1129 pair1388
    1388 pair_query1388.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1129 pair1388
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1129 pair1388
      19 46 25 38 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1129.permutations pair_query1388.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1129 pair1388
        1129 1388 163 3 5 3 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1129 pair_query1388
        holo_map163 holo_dim3 holo_nums3
        entry_holo3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 25 38 46
        40 2 27 5 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1298 ordered_query2592
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0761 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 38 25 46
        139 3 4 5 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1311 ordered_query1721
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 25 38 19
        139 3 13 9 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3107 ordered_query2565
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0243 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 38 25 19
        40 2 14 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3120 ordered_query1694
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0414 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1129_1428 :
    rowColumnCheck integerGrams directData pair1129 1428 = true := by
  apply row_decoded_column integerGrams directData pair1129 pair1428
    1428 pair_query1428.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1129 pair1428
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1129 pair1428
      19 46 26 37 0
      0 0 0 0
      pair_query1129.permutations pair_query1428.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1129 pair1428
        1129 1428 163 3 5 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1129 pair_query1428
        holo_map163 holo_dim3 holo_nums3
        entry_holo3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 26 37 46
        32 1 33 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1299 ordered_query2525
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1327 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 37 26 46
        131 3 2 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1310 ordered_query1788
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 26 37 19
        131 3 13 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3108 ordered_query2498
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0241 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 37 26 19
        32 1 17 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3119 ordered_query1761
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0703 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1129_1694 :
    rowColumnCheck integerGrams directData pair1129 1694 = true := by
  apply row_decoded_column integerGrams directData pair1129 pair1694
    1694 pair_query1694.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1129 pair1694
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1129 pair1694
      19 46 33 44 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query1129.permutations pair_query1694.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1129 pair1694
        1129 1694 163 3 5 6 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1129 pair_query1694
        holo_map163 holo_dim3 holo_nums3
        entry_holo3_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 33 44 46
        34 1 23 27 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1306 ordered_query2994
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0947 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 44 33 46
        129 2 5 7 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1317 ordered_query2257
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 33 44 19
        129 2 16 14 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3115 ordered_query2967
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0462 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 44 33 19
        34 1 37 33 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3126 ordered_query2230
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1513 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_1129_2140 :
    rowColumnCheck integerGrams directData pair1129 2140 = true := by
  apply row_decoded_column integerGrams directData pair1129 pair2140
    2140 pair_query2140.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1129 pair2140
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1129 pair2140
      19 46 50 65 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1129.permutations pair_query2140.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1129 pair2140
        1129 2140 163 3 5 7 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1129 pair_query2140
        holo_map163 holo_dim3 holo_nums3
        entry_holo3_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 50 65 46
        19 2 4 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1323 ordered_query4401
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 65 50 46
        176 3 6 14 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1338 ordered_query3396
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0122 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 50 65 19
        176 3 17 12 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3132 ordered_query4374
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 65 50 19
        19 2 23 13 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3147 ordered_query3369
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0657 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1129_2205 :
    rowColumnCheck integerGrams directData pair1129 2205 = true := by
  apply row_decoded_column integerGrams directData pair1129 pair2205
    2205 pair_query2205.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1129 pair2205
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1129 pair2205
      19 46 55 60 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query1129.permutations pair_query2205.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1129 pair2205
        1129 2205 163 3 5 8 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1129 pair_query2205
        holo_map163 holo_dim3 holo_nums3
        entry_holo3_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 55 60 46
        177 3 6 16 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1328 ordered_query4066
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 60 55 46
        18 2 4 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1333 ordered_query3731
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 55 60 19
        18 2 27 13 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3137 ordered_query4039
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0769 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 60 55 19
        177 3 15 12 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3142 ordered_query3704
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0282 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_1130_0249 :
    rowColumnCheck integerGrams directData pair1130 249 = true := by
  apply row_decoded_column integerGrams directData pair1130 pair0249
    249 pair_query0249.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1130 pair0249
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1130 pair0249
      19 47 3 54 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query1130.permutations pair_query0249.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1130 pair0249
        1130 249 147 3 2 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1130 pair_query0249
        holo_map147 holo_dim3 holo_nums3
        entry_holo3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 3 54 47
        2 1 13 18 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1276 ordered_query3665
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0538 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 54 3 47
        145 2 5 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1327 ordered_query0248
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 3 54 19
        145 2 10 14 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3152 ordered_query3637
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0294 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 54 3 19
        2 1 8 3 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query3203 ordered_query0220
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0323 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_1130_0986 :
    rowColumnCheck integerGrams directData pair1130 986 = true := by
  apply row_decoded_column integerGrams directData pair1130 pair0986
    986 pair_query0986.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1130 pair0986
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1130 pair0986
      19 47 16 50 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query1130.permutations pair_query0986.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1130 pair0986
        1130 986 147 3 2 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1130 pair_query0986
        holo_map147 holo_dim3 holo_nums3
        entry_holo3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 16 50 47
        128 1 14 18 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1289 ordered_query3397
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0578 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 50 16 47
        19 2 4 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1323 ordered_query1119
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 16 50 19
        19 2 10 13 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3165 ordered_query3369
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0293 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 50 16 19
        128 1 8 4 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query3199 ordered_query1091
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0324 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_1130_1035 :
    rowColumnCheck integerGrams directData pair1130 1035 = true := by
  apply row_decoded_column integerGrams directData pair1130 pair1035
    1035 pair_query1035.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1130 pair1035
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1130 pair1035
      19 47 17 49 0
      0 0 0 0
      pair_query1130.permutations pair_query1035.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1130 pair1035
        1130 1035 147 3 2 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1130 pair_query1035
        holo_map147 holo_dim3 holo_nums3
        entry_holo3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 17 49 47
        136 1 34 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1290 ordered_query3330
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1378 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 49 17 47
        27 3 4 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1322 ordered_query1186
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 17 49 19
        27 3 7 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3166 ordered_query3302
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 49 17 19
        136 1 8 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3198 ordered_query1158
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0344 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1130_1083 :
    rowColumnCheck integerGrams directData pair1130 1083 = true := by
  apply row_decoded_column integerGrams directData pair1130 pair1083
    1083 pair_query1083.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1130 pair1083
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1130 pair1083
      19 47 18 48 0
      0 0 0 0
      pair_query1130.permutations pair_query1083.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1130 pair1083
        1130 1083 147 3 2 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1130 pair_query1083
        holo_map147 holo_dim3 holo_nums3
        entry_holo3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 18 48 47
        8 1 34 18 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1291 ordered_query3263
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1378 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 48 18 47
        155 3 4 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1321 ordered_query1253
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 18 48 19
        155 3 7 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3167 ordered_query3235
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 48 18 19
        8 1 8 24 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3197 ordered_query1225
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0344 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1130_1130 :
    rowColumnCheck integerGrams directData pair1130 1130 = true := by
  apply row_decoded_column integerGrams directData pair1130 pair1130
    1130 pair_query1130.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1130 pair1130
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1130 pair1130
      19 47 19 47 199164090613591000243996319670
      (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560)
      pair_query1130.permutations pair_query1130.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1130 pair1130
        1130 1130 147 3 2 2 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query1130 pair_query1130
        holo_map147 holo_dim3 holo_nums3
        entry_holo3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 19 47 47
        0 0 19 47 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1292 ordered_query3196
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1320 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 47 19 47
        147 3 2 2 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query1320 ordered_query1320
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 19 47 19
        147 3 7 7 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query3168 ordered_query3168
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 47 19 19
        0 0 47 19 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3196 ordered_query1292
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3168 (by decide +kernel))
  · exact scalar036_03

theorem coefficient_1130_1447 :
    rowColumnCheck integerGrams directData pair1130 1447 = true := by
  apply row_decoded_column integerGrams directData pair1130 pair1447
    1447 pair_query1447.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1130 pair1447
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1130 pair1447
      19 47 26 56 0
      0 0 0 0
      pair_query1130.permutations pair_query1447.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1130 pair1447
        1130 1447 147 3 2 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1130 pair_query1447
        holo_map147 holo_dim3 holo_nums3
        entry_holo3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 26 56 47
        32 1 33 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1299 ordered_query3799
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1338 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 56 26 47
        179 3 5 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1329 ordered_query1789
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 26 56 19
        179 3 7 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3175 ordered_query3771
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 56 26 19
        32 1 8 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3205 ordered_query1761
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0343 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1130_1705 :
    rowColumnCheck integerGrams directData pair1130 1705 = true := by
  apply row_decoded_column integerGrams directData pair1130 pair1705
    1705 pair_query1705.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1130 pair1705
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1130 pair1705
      19 47 33 55 0
      0 0 0 0
      pair_query1130.permutations pair_query1705.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1130 pair1705
        1130 1705 147 3 2 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1130 pair_query1705
        holo_map147 holo_dim3 holo_nums3
        entry_holo3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 33 55 47
        34 1 23 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1306 ordered_query3732
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0938 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 55 33 47
        177 3 6 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1328 ordered_query2258
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 33 55 19
        177 3 7 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3182 ordered_query3704
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 55 33 19
        34 1 8 33 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3204 ordered_query2230
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0353 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1130_1924 :
    rowColumnCheck integerGrams directData pair1130 1924 = true := by
  apply row_decoded_column integerGrams directData pair1130 pair1924
    1924 pair_query1924.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1130 pair1924
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1130 pair1924
      19 47 40 64 0
      0 0 0 0
      pair_query1130.permutations pair_query1924.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1130 pair1924
        1130 1924 147 3 2 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1130 pair_query1924
        holo_map147 holo_dim3 holo_nums3
        entry_holo3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 40 64 47
        3 2 4 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1313 ordered_query4335
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 64 40 47
        144 2 5 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1337 ordered_query2727
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 40 64 19
        144 2 20 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3189 ordered_query4307
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0574 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 64 40 19
        3 2 20 13 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3213 ordered_query2699
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0573 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1130_2018 :
    rowColumnCheck integerGrams directData pair1130 2018 = true := by
  apply row_decoded_column integerGrams directData pair1130 pair2018
    2018 pair_query2018.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1130 pair2018
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1130 pair2018
      19 47 44 60 0
      0 0 0 0
      pair_query1130.permutations pair_query2018.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1130 pair2018
        1130 2018 147 3 2 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1130 pair_query2018
        holo_map147 holo_dim3 holo_nums3
        entry_holo3_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 44 60 47
        129 2 5 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1317 ordered_query4067
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 60 44 47
        18 2 4 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1333 ordered_query2995
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 44 60 19
        18 2 20 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3193 ordered_query4039
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0573 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 60 44 19
        129 2 20 14 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3209 ordered_query2967
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0574 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1131_0185 :
    rowColumnCheck integerGrams directData pair1131 185 = true := by
  apply row_decoded_column integerGrams directData pair1131 pair0185
    185 pair_query0185.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1131 pair0185
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1131 pair0185
      19 48 2 54 0
      0 0 0 0
      pair_query1131.permutations pair_query0185.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1131 pair0185
        1131 185 155 3 4 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1131 pair_query0185
        holo_map155 holo_dim3 holo_nums3
        entry_holo3_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 2 54 48
        10 2 19 15 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1275 ordered_query3666
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0547 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 54 2 48
        145 2 5 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1327 ordered_query0182
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 2 54 19
        145 2 19 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3218 ordered_query3637
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0546 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 54 2 19
        10 2 6 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3270 ordered_query0153
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0176 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1131_0985 :
    rowColumnCheck integerGrams directData pair1131 985 = true := by
  apply row_decoded_column integerGrams directData pair1131 pair0985
    985 pair_query0985.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1131 pair0985
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1131 pair0985
      19 48 16 49 0
      0 0 0 0
      pair_query1131.permutations pair_query0985.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1131 pair0985
        1131 985 155 3 4 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1131 pair_query0985
        holo_map155 holo_dim3 holo_nums3
        entry_holo3_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 16 49 48
        128 1 14 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1289 ordered_query3331
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0588 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 49 16 48
        27 3 4 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1322 ordered_query1120
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 16 49 19
        27 3 8 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3232 ordered_query3302
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 49 16 19
        128 1 38 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3265 ordered_query1091
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1524 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1131_1036 :
    rowColumnCheck integerGrams directData pair1131 1036 = true := by
  apply row_decoded_column integerGrams directData pair1131 pair1036
    1036 pair_query1036.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1131 pair1036
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1131 pair1036
      19 48 17 50 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query1131.permutations pair_query1036.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1131 pair1036
        1131 1036 155 3 4 3 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1131 pair_query1036
        holo_map155 holo_dim3 holo_nums3
        entry_holo3_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 17 50 48
        136 1 34 38 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1290 ordered_query3398
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1398 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 50 17 48
        19 2 4 2 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1323 ordered_query1187
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 17 50 19
        19 2 11 13 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3233 ordered_query3369
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0321 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 50 17 19
        136 1 28 24 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3266 ordered_query1158
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1144 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_1131_1082 :
    rowColumnCheck integerGrams directData pair1131 1082 = true := by
  apply row_decoded_column integerGrams directData pair1131 pair1082
    1082 pair_query1082.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1131 pair1082
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1131 pair1082
      19 48 18 47 0
      0 0 0 0
      pair_query1131.permutations pair_query1082.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1131 pair1082
        1131 1082 155 3 4 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1131 pair_query1082
        holo_map155 holo_dim3 holo_nums3
        entry_holo3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 18 47 48
        8 1 34 8 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1291 ordered_query3197
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1368 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 47 18 48
        147 3 2 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1320 ordered_query1254
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 18 47 19
        147 3 10 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3234 ordered_query3168
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 47 18 19
        8 1 18 24 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3263 ordered_query1225
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0744 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1131_1131 :
    rowColumnCheck integerGrams directData pair1131 1131 = true := by
  apply row_decoded_column integerGrams directData pair1131 pair1131
    1131 pair_query1131.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1131 pair1131
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1131 pair1131
      19 48 19 48 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1131.permutations pair_query1131.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1131 pair1131
        1131 1131 155 3 4 4 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1131 pair_query1131
        holo_map155 holo_dim3 holo_nums3
        entry_holo3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 19 48 48
        0 0 19 48 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1292 ordered_query3264
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1321 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 48 19 48
        155 3 4 4 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1321 ordered_query1321
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 19 48 19
        155 3 9 9 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3235 ordered_query3235
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 48 19 19
        0 0 48 19 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3264 ordered_query1292
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3235 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1131_1406 :
    rowColumnCheck integerGrams directData pair1131 1406 = true := by
  apply row_decoded_column integerGrams directData pair1131 pair1406
    1406 pair_query1406.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1131 pair1406
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1131 pair1406
      19 48 25 56 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1131.permutations pair_query1406.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1131 pair1406
        1131 1406 155 3 4 5 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1131 pair_query1406
        holo_map155 holo_dim3 holo_nums3
        entry_holo3_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 25 56 48
        40 2 27 15 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1298 ordered_query3800
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0771 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 56 25 48
        179 3 5 3 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1329 ordered_query1723
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 25 56 19
        179 3 10 13 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3241 ordered_query3771
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 56 25 19
        40 2 6 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3272 ordered_query1694
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0190 (by decide +kernel))
  · exact scalar056_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1131_1671 :
    rowColumnCheck integerGrams directData pair1131 1671 = true := by
  apply row_decoded_column integerGrams directData pair1131 pair1671
    1671 pair_query1671.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1131 pair1671
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1131 pair1671
      19 48 32 55 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1131.permutations pair_query1671.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1131 pair1671
        1131 1671 155 3 4 6 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1131 pair_query1671
        holo_map155 holo_dim3 holo_nums3
        entry_holo3_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 32 55 48
        42 2 23 15 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1305 ordered_query3733
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0659 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 55 32 48
        177 3 6 3 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1328 ordered_query2192
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0111 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 32 55 19
        177 3 10 12 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3248 ordered_query3704
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 55 32 19
        42 2 6 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3271 ordered_query2163
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0194 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1131_1897 :
    rowColumnCheck integerGrams directData pair1131 1897 = true := by
  apply row_decoded_column integerGrams directData pair1131 pair1897
    1897 pair_query1897.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1131 pair1897
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1131 pair1897
      19 48 39 64 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query1131.permutations pair_query1897.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1131 pair1897
        1131 1897 155 3 4 7 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1131 pair_query1897
        holo_map155 holo_dim3 holo_nums3
        entry_holo3_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 39 64 48
        11 3 4 17 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1312 ordered_query4336
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 64 39 48
        144 2 5 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1337 ordered_query2661
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 39 64 19
        144 2 23 14 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3255 ordered_query4307
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0658 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 64 39 19
        11 3 14 9 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3280 ordered_query2632
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0261 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_1131_2017 :
    rowColumnCheck integerGrams directData pair1131 2017 = true := by
  apply row_decoded_column integerGrams directData pair1131 pair2017
    2017 pair_query2017.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1131 pair2017
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1131 pair2017
      19 48 44 59 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1131.permutations pair_query2017.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1131 pair2017
        1131 2017 155 3 4 8 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1131 pair_query2017
        holo_map155 holo_dim3 holo_nums3
        entry_holo3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 44 59 48
        129 2 5 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1317 ordered_query4001
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 59 44 48
        26 3 4 17 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1332 ordered_query2996
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 44 59 19
        26 3 14 9 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3260 ordered_query3972
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0261 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 59 44 19
        129 2 23 14 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3275 ordered_query2967
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0658 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1132_0120 :
    rowColumnCheck integerGrams directData pair1132 120 = true := by
  apply row_decoded_column integerGrams directData pair1132 pair0120
    120 pair_query0120.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1132 pair0120
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1132 pair0120
      19 49 1 54 0
      0 0 0 0
      pair_query1132.permutations pair_query0120.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1132 pair0120
        1132 120 27 3 4 0 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1132 pair_query0120
        holo_map027 holo_dim3 holo_nums3
        entry_holo3_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 1 54 49
        138 2 19 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1274 ordered_query3667
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0547 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 54 1 49
        145 2 5 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1327 ordered_query0116
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 1 54 19
        145 2 18 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3284 ordered_query3637
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0518 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 54 1 19
        138 2 6 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3337 ordered_query0086
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0176 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1132_0984 :
    rowColumnCheck integerGrams directData pair1132 984 = true := by
  apply row_decoded_column integerGrams directData pair1132 pair0984
    984 pair_query0984.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1132 pair0984
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1132 pair0984
      19 49 16 48 0
      0 0 0 0
      pair_query1132.permutations pair_query0984.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1132 pair0984
        1132 984 27 3 4 1 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1132 pair_query0984
        holo_map027 holo_dim3 holo_nums3
        entry_holo3_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 16 48 49
        128 1 14 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1289 ordered_query3265
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0598 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 48 16 49
        155 3 4 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1321 ordered_query1121
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 16 48 19
        155 3 8 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3299 ordered_query3235
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 48 16 19
        128 1 28 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3331 ordered_query1091
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1124 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1132_1033 :
    rowColumnCheck integerGrams directData pair1132 1033 = true := by
  apply row_decoded_column integerGrams directData pair1132 pair1033
    1033 pair_query1033.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1132 pair1033
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1132 pair1033
      19 49 17 47 0
      0 0 0 0
      pair_query1132.permutations pair_query1033.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1132 pair1033
        1132 1033 27 3 4 2 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1132 pair_query1033
        holo_map027 holo_dim3 holo_nums3
        entry_holo3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 17 47 49
        136 1 34 8 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1290 ordered_query3198
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1368 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 47 17 49
        147 3 2 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1320 ordered_query1188
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 17 47 19
        147 3 9 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3300 ordered_query3168
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 47 17 19
        136 1 18 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3330 ordered_query1158
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0744 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1132_1085 :
    rowColumnCheck integerGrams directData pair1132 1085 = true := by
  apply row_decoded_column integerGrams directData pair1132 pair1085
    1085 pair_query1085.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1132 pair1085
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1132 pair1085
      19 49 18 50 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query1132.permutations pair_query1085.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1132 pair1085
        1132 1085 27 3 4 3 9
        1 1 (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1132 pair_query1085
        holo_map027 holo_dim3 holo_nums3
        entry_holo3_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 18 50 49
        8 1 34 38 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1291 ordered_query3399
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1398 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 50 18 49
        19 2 4 3 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1323 ordered_query1255
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 18 50 19
        19 2 12 13 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3301 ordered_query3369
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0349 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 50 18 19
        8 1 28 24 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3333 ordered_query1225
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1144 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_1132_1132 :
    rowColumnCheck integerGrams directData pair1132 1132 = true := by
  apply row_decoded_column integerGrams directData pair1132 pair1132
    1132 pair_query1132.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1132 pair1132
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1132 pair1132
      19 49 19 49 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1132.permutations pair_query1132.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1132 pair1132
        1132 1132 27 3 4 4 9
        1 1 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1132 pair_query1132
        holo_map027 holo_dim3 holo_nums3
        entry_holo3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 19 49 49
        0 0 19 49 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1292 ordered_query3332
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 49 19 49
        27 3 4 4 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1322 ordered_query1322
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 19 49 19
        27 3 9 9 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3302 ordered_query3302
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 49 19 19
        0 0 49 19 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3332 ordered_query1292
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3302 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1132_1364 :
    rowColumnCheck integerGrams directData pair1132 1364 = true := by
  apply row_decoded_column integerGrams directData pair1132 pair1364
    1364 pair_query1364.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1132 pair1364
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1132 pair1364
      19 49 24 56 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1132.permutations pair_query1364.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1132 pair1364
        1132 1364 27 3 4 5 9
        1 1 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1132 pair_query1364
        holo_map027 holo_dim3 holo_nums3
        entry_holo3_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 24 56 49
        168 2 27 15 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1297 ordered_query3801
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0771 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 56 24 49
        179 3 5 4 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1329 ordered_query1657
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 24 56 19
        179 3 9 13 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3307 ordered_query3771
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 56 24 19
        168 2 6 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3339 ordered_query1627
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0190 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1132_1636 :
    rowColumnCheck integerGrams directData pair1132 1636 = true := by
  apply row_decoded_column integerGrams directData pair1132 pair1636
    1636 pair_query1636.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1132 pair1636
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1132 pair1636
      19 49 31 55 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1132.permutations pair_query1636.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1132 pair1636
        1132 1636 27 3 4 6 9
        1 1 (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1132 pair_query1636
        holo_map027 holo_dim3 holo_nums3
        entry_holo3_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 31 55 49
        170 2 23 15 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1304 ordered_query3734
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0659 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 55 31 49
        177 3 6 4 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1328 ordered_query2126
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 31 55 19
        177 3 9 12 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3314 ordered_query3704
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 55 31 19
        170 2 6 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3338 ordered_query2096
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0194 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1132_1869 :
    rowColumnCheck integerGrams directData pair1132 1869 = true := by
  apply row_decoded_column integerGrams directData pair1132 pair1869
    1869 pair_query1869.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1132 pair1869
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1132 pair1869
      19 49 38 64 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query1132.permutations pair_query1869.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1132 pair1869
        1132 1869 27 3 4 7 9
        1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1132 pair_query1869
        holo_map027 holo_dim3 holo_nums3
        entry_holo3_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 38 64 49
        139 3 4 17 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1311 ordered_query4337
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 64 38 49
        144 2 5 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1337 ordered_query2595
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 38 64 19
        144 2 22 14 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3321 ordered_query4307
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0630 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 64 38 19
        139 3 14 9 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3347 ordered_query2565
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0261 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_1132_2016 :
    rowColumnCheck integerGrams directData pair1132 2016 = true := by
  apply row_decoded_column integerGrams directData pair1132 pair2016
    2016 pair_query2016.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1132 pair2016
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1132 pair2016
      19 49 44 58 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1132.permutations pair_query2016.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1132 pair2016
        1132 2016 27 3 4 8 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1132 pair_query2016
        holo_map027 holo_dim3 holo_nums3
        entry_holo3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 44 58 49
        129 2 5 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1317 ordered_query3935
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 58 44 49
        154 3 4 17 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1331 ordered_query2997
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 44 58 19
        154 3 14 9 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3327 ordered_query3905
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0261 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 58 44 19
        129 2 22 14 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3341 ordered_query2967
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0630 (by decide +kernel))
  · exact scalar056_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1133_0054 :
    rowColumnCheck integerGrams directData pair1133 54 = true := by
  apply row_decoded_column integerGrams directData pair1133 pair0054
    54 pair_query0054.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1133 pair0054
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1133 pair0054
      19 50 0 54 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query1133.permutations pair_query0054.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1133 pair0054
        1133 54 19 2 4 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query1133 pair_query0054
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 0 54 50
        130 2 17 15 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query1273 ordered_query3668
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0491 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 54 0 50
        145 2 5 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query1327 ordered_query0050
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 0 54 19
        145 2 17 14 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query3350 ordered_query3637
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0490 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 54 0 19
        130 2 6 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query3404 ordered_query0019
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0168 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_1133_0983 :
    rowColumnCheck integerGrams directData pair1133 983 = true := by
  apply row_decoded_column integerGrams directData pair1133 pair0983
    983 pair_query0983.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1133 pair0983
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1133 pair0983
      19 50 16 47 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query1133.permutations pair_query0983.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1133 pair0983
        1133 983 19 2 4 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query1133 pair_query0983
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 16 47 50
        128 1 14 8 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1289 ordered_query3199
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0568 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 47 16 50
        147 3 2 1 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1320 ordered_query1122
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 16 47 19
        147 3 8 7 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3366 ordered_query3168
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 47 16 19
        128 1 18 4 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3397 ordered_query1091
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0724 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_1133_1034 :
    rowColumnCheck integerGrams directData pair1133 1034 = true := by
  apply row_decoded_column integerGrams directData pair1133 pair1034
    1034 pair_query1034.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1133 pair1034
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1133 pair1034
      19 50 17 48 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1133.permutations pair_query1034.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1133 pair1034
        1133 1034 19 2 4 2 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1133 pair_query1034
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 17 48 50
        136 1 34 28 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1290 ordered_query3266
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1388 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 48 17 50
        155 3 4 3 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1321 ordered_query1189
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 17 48 19
        155 3 10 9 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3367 ordered_query3235
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 48 17 19
        136 1 38 24 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3398 ordered_query1158
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1544 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1133_1084 :
    rowColumnCheck integerGrams directData pair1133 1084 = true := by
  apply row_decoded_column integerGrams directData pair1133 pair1084
    1084 pair_query1084.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1133 pair1084
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1133 pair1084
      19 50 18 49 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1133.permutations pair_query1084.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1133 pair1084
        1133 1084 19 2 4 3 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1133 pair_query1084
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 18 49 50
        8 1 34 28 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1291 ordered_query3333
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1388 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 49 18 50
        27 3 4 3 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1322 ordered_query1256
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 18 49 19
        27 3 10 9 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3368 ordered_query3302
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 49 18 19
        8 1 38 24 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3399 ordered_query1225
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1544 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1133_1133 :
    rowColumnCheck integerGrams directData pair1133 1133 = true := by
  apply row_decoded_column integerGrams directData pair1133 pair1133
    1133 pair_query1133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1133 pair1133
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1133 pair1133
      19 50 19 50 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query1133.permutations pair_query1133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1133 pair1133
        1133 1133 19 2 4 4 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query1133 pair_query1133
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 19 50 50
        0 0 19 50 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query1292 ordered_query3400
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 50 19 50
        19 2 4 4 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query1323 ordered_query1323
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 19 50 19
        19 2 13 13 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query3369 ordered_query3369
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0377 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 50 19 19
        0 0 50 19 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query3400 ordered_query1292
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3369 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_1133_1181 :
    rowColumnCheck integerGrams directData pair1133 1181 = true := by
  apply row_decoded_column integerGrams directData pair1133 pair1181
    1181 pair_query1181.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1133 pair1181
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1133 pair1181
      19 50 20 51 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1133.permutations pair_query1181.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1133 pair1181
        1133 1181 19 2 4 5 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1133 pair_query1181
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 20 51 50
        132 2 2 15 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1293 ordered_query3467
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 51 20 50
        151 4 1 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1324 ordered_query1390
        mixed_map151 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 20 51 19
        151 4 3 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3370 ordered_query3436
        mixed_map151 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 51 20 19
        132 2 6 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3401 ordered_query1359
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0179 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1133_1228 :
    rowColumnCheck integerGrams directData pair1133 1228 = true := by
  apply row_decoded_column integerGrams directData pair1133 pair1228
    1228 pair_query1228.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1133 pair1228
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1133 pair1228
      19 50 21 52 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1133.permutations pair_query1228.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1133 pair1228
        1133 1228 19 2 4 6 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1133 pair_query1228
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 21 52 50
        196 2 2 15 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1294 ordered_query3534
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 52 21 50
        215 4 1 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1325 ordered_query1457
        mixed_map215 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 21 52 19
        215 4 3 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3371 ordered_query3503
        mixed_map215 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 52 21 19
        196 2 6 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3402 ordered_query1426
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0179 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1133_1274 :
    rowColumnCheck integerGrams directData pair1133 1274 = true := by
  apply row_decoded_column integerGrams directData pair1133 pair1274
    1274 pair_query1274.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1133 pair1274
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1133 pair1274
      19 50 22 53 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1133.permutations pair_query1274.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1133 pair1274
        1133 1274 19 2 4 7 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1133 pair_query1274
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 22 53 50
        192 2 2 15 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1295 ordered_query3601
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 53 22 50
        211 4 1 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1326 ordered_query1524
        mixed_map211 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 22 53 19
        211 4 3 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3372 ordered_query3570
        mixed_map211 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 53 22 19
        192 2 6 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3403 ordered_query1493
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0179 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1133_1321 :
    rowColumnCheck integerGrams directData pair1133 1321 = true := by
  apply row_decoded_column integerGrams directData pair1133 pair1321
    1321 pair_query1321.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1133 pair1321
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1133 pair1321
      19 50 23 56 0
      0 0 0 0
      pair_query1133.permutations pair_query1321.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1133 pair1321
        1133 1321 19 2 4 8 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1133 pair_query1321
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 23 56 50
        160 2 25 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1296 ordered_query3802
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0715 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 56 23 50
        179 3 5 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1329 ordered_query1591
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 23 56 19
        179 3 8 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3373 ordered_query3771
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 56 23 19
        160 2 6 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3406 ordered_query1560
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0188 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1133_1600 :
    rowColumnCheck integerGrams directData pair1133 1600 = true := by
  apply row_decoded_column integerGrams directData pair1133 pair1600
    1600 pair_query1600.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1133 pair1600
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1133 pair1600
      19 50 30 55 0
      0 0 0 0
      pair_query1133.permutations pair_query1600.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1133 pair1600
        1133 1600 19 2 4 9 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1133 pair_query1600
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 30 55 50
        162 2 21 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1303 ordered_query3735
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0603 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 55 30 50
        177 3 6 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1328 ordered_query2060
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 30 55 19
        177 3 8 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3380 ordered_query3704
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 55 30 19
        162 2 6 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3405 ordered_query2029
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0192 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1133_1840 :
    rowColumnCheck integerGrams directData pair1133 1840 = true := by
  apply row_decoded_column integerGrams directData pair1133 pair1840
    1840 pair_query1840.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1133 pair1840
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1133 pair1840
      19 50 37 64 0
      0 0 0 0
      pair_query1133.permutations pair_query1840.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1133 pair1840
        1133 1840 19 2 4 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1133 pair_query1840
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 37 64 50
        131 3 2 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1310 ordered_query4338
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 64 37 50
        144 2 5 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1337 ordered_query2529
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 37 64 19
        144 2 21 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3387 ordered_query4307
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0602 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 64 37 19
        131 3 14 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3414 ordered_query2498
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0259 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1133_2015 :
    rowColumnCheck integerGrams directData pair1133 2015 = true := by
  apply row_decoded_column integerGrams directData pair1133 pair2015
    2015 pair_query2015.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1133 pair2015
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1133 pair2015
      19 50 44 57 0
      0 0 0 0
      pair_query1133.permutations pair_query2015.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1133 pair2015
        1133 2015 19 2 4 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1133 pair_query2015
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 44 57 50
        129 2 5 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1317 ordered_query3869
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 57 44 50
        146 3 2 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1330 ordered_query2998
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 44 57 19
        146 3 14 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3394 ordered_query3838
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 57 44 19
        129 2 21 14 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3407 ordered_query2967
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0602 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1133_2046 :
    rowColumnCheck integerGrams directData pair1133 2046 = true := by
  apply row_decoded_column integerGrams directData pair1133 pair2046
    2046 pair_query2046.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1133 pair2046
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1133 pair2046
      19 50 45 66 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1133.permutations pair_query2046.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1133 pair2046
        1133 2046 19 2 4 12 14
        1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1133 pair_query2046
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 45 66 50
        161 3 6 17 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1318 ordered_query4472
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 66 45 50
        178 3 5 17 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1339 ordered_query3065
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 45 66 19
        178 3 14 13 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3395 ordered_query4441
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0265 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 66 45 19
        161 3 14 12 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3416 ordered_query3034
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0264 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1133_2066 :
    rowColumnCheck integerGrams directData pair1133 2066 = true := by
  apply row_decoded_column integerGrams directData pair1133 pair2066
    2066 pair_query2066.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1133 pair2066
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1133 pair2066
      19 50 46 65 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1133.permutations pair_query2066.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1133 pair2066
        1133 2066 19 2 4 13 14
        1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1133 pair_query2066
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 46 65 50
        163 3 5 17 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1319 ordered_query4405
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 65 46 50
        176 3 6 17 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1338 ordered_query3132
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 46 65 19
        176 3 14 12 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3396 ordered_query4374
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0264 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 65 46 19
        163 3 14 13 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3415 ordered_query3101
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0265 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1134_0495 :
    rowColumnCheck integerGrams directData pair1134 495 = true := by
  apply row_decoded_column integerGrams directData pair1134 pair0495
    495 pair_query0495.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1134 pair0495
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1134 pair0495
      19 51 7 54 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1134.permutations pair_query0495.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1134 pair0495
        1134 495 151 4 1 0 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1134 pair_query0495
        holo_map151 holo_dim4 holo_nums4
        entry_holo4_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 7 54 51
        6 2 13 15 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1280 ordered_query3669
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0379 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 54 7 51
        145 2 5 2 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1327 ordered_query0520
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 7 54 19
        145 2 11 14 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3424 ordered_query3637
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 54 7 19
        6 2 6 4 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3471 ordered_query0488
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0172 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_1134_1134 :
    rowColumnCheck integerGrams directData pair1134 1134 = true := by
  apply row_decoded_column integerGrams directData pair1134 pair1134
    1134 pair_query1134.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1134 pair1134
    23865452385123749400000000000 16 4
    (227743969439625515116029465312 + (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1134 pair1134
      19 51 19 51 227743969439625515116029465312
      13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552
      pair_query1134.permutations pair_query1134.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1134 pair1134
        1134 1134 151 4 1 1 3
        1 1 227743969439625515116029465312 227743969439625515116029465312
        _ _ IntegerQuarticData.holo4 pair_query1134 pair_query1134
        holo_map151 holo_dim4 holo_nums4
        entry_holo4_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 19 51 51
        0 0 19 51 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query1292 ordered_query3468
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1324 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 51 19 51
        151 4 1 1 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query1324 ordered_query1324
        mixed_map151 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 19 51 19
        151 4 4 4 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query3436 ordered_query3436
        mixed_map151 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 51 19 19
        0 0 51 19 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query3468 ordered_query1292
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3436 (by decide +kernel))
  · exact scalar036_04

theorem coefficient_1134_1180 :
    rowColumnCheck integerGrams directData pair1134 1180 = true := by
  apply row_decoded_column integerGrams directData pair1134 pair1180
    1180 pair_query1180.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1134 pair1180
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1134 pair1180
      19 51 20 50 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1134.permutations pair_query1180.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1134 pair1180
        1134 1180 151 4 1 2 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1134 pair_query1180
        holo_map151 holo_dim4 holo_nums4
        entry_holo4_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 20 50 51
        132 2 2 6 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1293 ordered_query3401
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 50 20 51
        19 2 4 5 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1323 ordered_query1391
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 20 50 19
        19 2 14 13 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3437 ordered_query3369
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0405 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 50 20 19
        132 2 15 11 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3467 ordered_query1359
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0431 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_1135_0725 :
    rowColumnCheck integerGrams directData pair1135 725 = true := by
  apply row_decoded_column integerGrams directData pair1135 pair0725
    725 pair_query0725.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1135 pair0725
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1135 pair0725
      19 52 11 54 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1135.permutations pair_query0725.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1135 pair0725
        1135 725 215 4 1 0 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1135 pair_query0725
        holo_map215 holo_dim4 holo_nums4
        entry_holo4_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 11 54 52
        70 2 13 15 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1284 ordered_query3670
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0379 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 54 11 52
        145 2 5 3 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1327 ordered_query0789
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 11 54 19
        145 2 12 14 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3495 ordered_query3637
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0350 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 54 11 19
        70 2 6 4 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3538 ordered_query0756
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0172 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_1135_1135 :
    rowColumnCheck integerGrams directData pair1135 1135 = true := by
  apply row_decoded_column integerGrams directData pair1135 pair1135
    1135 pair_query1135.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1135 pair1135
    23865452385123749400000000000 16 4
    (227743969439625515116029465312 + (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1135 pair1135
      19 52 19 52 227743969439625515116029465312
      13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552
      pair_query1135.permutations pair_query1135.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1135 pair1135
        1135 1135 215 4 1 1 3
        1 1 227743969439625515116029465312 227743969439625515116029465312
        _ _ IntegerQuarticData.holo4 pair_query1135 pair_query1135
        holo_map215 holo_dim4 holo_nums4
        entry_holo4_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 19 52 52
        0 0 19 52 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query1292 ordered_query3536
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1325 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 52 19 52
        215 4 1 1 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query1325 ordered_query1325
        mixed_map215 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 19 52 19
        215 4 4 4 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query3503 ordered_query3503
        mixed_map215 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 52 19 19
        0 0 52 19 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query3536 ordered_query1292
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3503 (by decide +kernel))
  · exact scalar036_04

theorem coefficient_1135_1226 :
    rowColumnCheck integerGrams directData pair1135 1226 = true := by
  apply row_decoded_column integerGrams directData pair1135 pair1226
    1226 pair_query1226.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1135 pair1226
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1135 pair1226
      19 52 21 50 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1135.permutations pair_query1226.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1135 pair1226
        1135 1226 215 4 1 2 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1135 pair_query1226
        holo_map215 holo_dim4 holo_nums4
        entry_holo4_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 21 50 52
        196 2 2 6 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1294 ordered_query3402
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 50 21 52
        19 2 4 6 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1323 ordered_query1459
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 21 50 19
        19 2 15 13 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3505 ordered_query3369
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0433 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 50 21 19
        196 2 15 11 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3534 ordered_query1426
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0431 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_1136_0939 :
    rowColumnCheck integerGrams directData pair1136 939 = true := by
  apply row_decoded_column integerGrams directData pair1136 pair0939
    939 pair_query0939.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1136 pair0939
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1136 pair0939
      19 53 15 54 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1136.permutations pair_query0939.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1136 pair0939
        1136 939 211 4 1 0 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1136 pair_query0939
        holo_map211 holo_dim4 holo_nums4
        entry_holo4_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 15 54 53
        66 2 13 15 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1288 ordered_query3671
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0379 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 54 15 53
        145 2 5 4 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1327 ordered_query1058
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 15 54 19
        145 2 13 14 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3566 ordered_query3637
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0378 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 54 15 19
        66 2 6 4 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3605 ordered_query1024
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0172 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_1136_1136 :
    rowColumnCheck integerGrams directData pair1136 1136 = true := by
  apply row_decoded_column integerGrams directData pair1136 pair1136
    1136 pair_query1136.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1136 pair1136
    23865452385123749400000000000 16 4
    (227743969439625515116029465312 + (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1136 pair1136
      19 53 19 53 227743969439625515116029465312
      13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552
      pair_query1136.permutations pair_query1136.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1136 pair1136
        1136 1136 211 4 1 1 3
        1 1 227743969439625515116029465312 227743969439625515116029465312
        _ _ IntegerQuarticData.holo4 pair_query1136 pair_query1136
        holo_map211 holo_dim4 holo_nums4
        entry_holo4_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 19 53 53
        0 0 19 53 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query1292 ordered_query3604
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1326 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 53 19 53
        211 4 1 1 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query1326 ordered_query1326
        mixed_map211 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 19 53 19
        211 4 4 4 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query3570 ordered_query3570
        mixed_map211 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 53 19 19
        0 0 53 19 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query3604 ordered_query1292
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3570 (by decide +kernel))
  · exact scalar036_04

theorem coefficient_1136_1271 :
    rowColumnCheck integerGrams directData pair1136 1271 = true := by
  apply row_decoded_column integerGrams directData pair1136 pair1271
    1271 pair_query1271.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1136 pair1271
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1136 pair1271
      19 53 22 50 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1136.permutations pair_query1271.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1136 pair1271
        1136 1271 211 4 1 2 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1136 pair_query1271
        holo_map211 holo_dim4 holo_nums4
        entry_holo4_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 22 50 53
        192 2 2 6 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1295 ordered_query3403
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 50 22 53
        19 2 4 7 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1323 ordered_query1527
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 22 50 19
        19 2 16 13 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3573 ordered_query3369
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0461 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 50 22 19
        192 2 15 11 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3601 ordered_query1493
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0431 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_1137_0050 :
    rowColumnCheck integerGrams directData pair1137 50 = true := by
  apply row_decoded_column integerGrams directData pair1137 pair0050
    50 pair_query0050.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1137 pair0050
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1137 pair0050
      19 54 0 50 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query1137.permutations pair_query0050.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1137 pair0050
        1137 50 145 2 5 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query1137 pair_query0050
        holo_map145 holo_dim2 holo_nums2
        entry_holo2_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 0 50 54
        130 2 17 6 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query1273 ordered_query3404
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0482 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 50 0 54
        19 2 4 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query1323 ordered_query0054
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 0 50 19
        19 2 17 13 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query3618 ordered_query3369
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0489 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 50 0 19
        130 2 15 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query3668 ordered_query0019
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0420 (by decide +kernel))
  · exact scalar063_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1137_0115 :
    rowColumnCheck integerGrams directData pair1137 115 = true := by
  apply row_decoded_column integerGrams directData pair1137 pair0115
    115 pair_query0115.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1137 pair0115
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1137 pair0115
      19 54 1 49 0
      0 0 0 0
      pair_query1137.permutations pair_query0115.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1137 pair0115
        1137 115 145 2 5 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1137 pair_query0115
        holo_map145 holo_dim2 holo_nums2
        entry_holo2_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 1 49 54
        138 2 19 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1274 ordered_query3337
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0538 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 49 1 54
        27 3 4 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1322 ordered_query0121
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 1 49 19
        27 3 11 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3619 ordered_query3302
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0207 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 49 1 19
        138 2 15 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3667 ordered_query0086
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0428 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1137_0179 :
    rowColumnCheck integerGrams directData pair1137 179 = true := by
  apply row_decoded_column integerGrams directData pair1137 pair0179
    179 pair_query0179.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1137 pair0179
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1137 pair0179
      19 54 2 48 0
      0 0 0 0
      pair_query1137.permutations pair_query0179.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1137 pair0179
        1137 179 145 2 5 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1137 pair_query0179
        holo_map145 holo_dim2 holo_nums2
        entry_holo2_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 2 48 54
        10 2 19 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1275 ordered_query3270
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0538 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 48 2 54
        155 3 4 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1321 ordered_query0188
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 2 48 19
        155 3 11 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3620 ordered_query3235
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0207 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 48 2 19
        10 2 15 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3666 ordered_query0153
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0428 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1137_0242 :
    rowColumnCheck integerGrams directData pair1137 242 = true := by
  apply row_decoded_column integerGrams directData pair1137 pair0242
    242 pair_query0242.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1137 pair0242
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1137 pair0242
      19 54 3 47 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query1137.permutations pair_query0242.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1137 pair0242
        1137 242 145 2 5 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query1137 pair_query0242
        holo_map145 holo_dim2 holo_nums2
        entry_holo2_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 3 47 54
        2 1 13 8 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1276 ordered_query3203
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0528 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 47 3 54
        147 3 2 0 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1320 ordered_query0255
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 3 47 19
        147 3 11 7 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3621 ordered_query3168
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0205 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 47 3 19
        2 1 18 3 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3665 ordered_query0220
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0723 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_1137_0492 :
    rowColumnCheck integerGrams directData pair1137 492 = true := by
  apply row_decoded_column integerGrams directData pair1137 pair0492
    492 pair_query0492.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1137 pair0492
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1137 pair0492
      19 54 7 51 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1137.permutations pair_query0492.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1137 pair0492
        1137 492 145 2 5 2 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1137 pair_query0492
        holo_map145 holo_dim2 holo_nums2
        entry_holo2_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 7 51 54
        6 2 13 6 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1280 ordered_query3471
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0370 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 51 7 54
        151 4 1 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1324 ordered_query0523
        mixed_map151 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 7 51 19
        151 4 5 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3625 ordered_query3436
        mixed_map151 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 51 7 19
        6 2 15 4 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3669 ordered_query0488
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0424 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1137_0723 :
    rowColumnCheck integerGrams directData pair1137 723 = true := by
  apply row_decoded_column integerGrams directData pair1137 pair0723
    723 pair_query0723.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1137 pair0723
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1137 pair0723
      19 54 11 52 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1137.permutations pair_query0723.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1137 pair0723
        1137 723 145 2 5 3 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1137 pair_query0723
        holo_map145 holo_dim2 holo_nums2
        entry_holo2_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 11 52 54
        70 2 13 6 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1284 ordered_query3538
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0370 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 52 11 54
        215 4 1 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1325 ordered_query0791
        mixed_map215 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 11 52 19
        215 4 5 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3629 ordered_query3503
        mixed_map215 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 52 11 19
        70 2 15 4 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3670 ordered_query0756
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0424 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1137_0938 :
    rowColumnCheck integerGrams directData pair1137 938 = true := by
  apply row_decoded_column integerGrams directData pair1137 pair0938
    938 pair_query0938.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1137 pair0938
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1137 pair0938
      19 54 15 53 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1137.permutations pair_query0938.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1137 pair0938
        1137 938 145 2 5 4 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1137 pair_query0938
        holo_map145 holo_dim2 holo_nums2
        entry_holo2_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 15 53 54
        66 2 13 6 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1288 ordered_query3605
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0370 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 53 15 54
        211 4 1 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1326 ordered_query1059
        mixed_map211 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 15 53 19
        211 4 5 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3633 ordered_query3570
        mixed_map211 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 53 15 19
        66 2 15 4 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3671 ordered_query1024
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0424 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1137_1137 :
    rowColumnCheck integerGrams directData pair1137 1137 = true := by
  apply row_decoded_column integerGrams directData pair1137 pair1137
    1137 pair_query1137.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1137 pair1137
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1137 pair1137
      19 54 19 54 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query1137.permutations pair_query1137.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1137 pair1137
        1137 1137 145 2 5 5 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query1137 pair_query1137
        holo_map145 holo_dim2 holo_nums2
        entry_holo2_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 19 54 54
        0 0 19 54 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query1292 ordered_query3672
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1327 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 54 19 54
        145 2 5 5 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query1327 ordered_query1327
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 19 54 19
        145 2 14 14 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query3637 ordered_query3637
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0406 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 54 19 19
        0 0 54 19 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query3672 ordered_query1292
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3637 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_1137_1446 :
    rowColumnCheck integerGrams directData pair1137 1446 = true := by
  apply row_decoded_column integerGrams directData pair1137 pair1446
    1446 pair_query1446.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1137 pair1446
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1137 pair1446
      19 54 26 55 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1137.permutations pair_query1446.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1137 pair1446
        1137 1446 145 2 5 6 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1137 pair_query1446
        holo_map145 holo_dim2 holo_nums2
        entry_holo2_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 26 55 54
        32 1 33 28 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1299 ordered_query3739
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1348 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 55 26 54
        177 3 6 5 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1328 ordered_query1796
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 26 55 19
        177 3 13 12 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3644 ordered_query3704
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 55 26 19
        32 1 38 23 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3673 ordered_query1761
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1543 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1137_1706 :
    rowColumnCheck integerGrams directData pair1137 1706 = true := by
  apply row_decoded_column integerGrams directData pair1137 pair1706
    1706 pair_query1706.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1137 pair1706
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1137 pair1706
      19 54 33 56 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1137.permutations pair_query1706.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1137 pair1706
        1137 1706 145 2 5 7 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1137 pair_query1706
        holo_map145 holo_dim2 holo_nums2
        entry_holo2_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 33 56 54
        34 1 23 38 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1306 ordered_query3806
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0958 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 56 33 54
        179 3 5 6 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1329 ordered_query2265
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0096 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 33 56 19
        179 3 12 13 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3651 ordered_query3771
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 56 33 19
        34 1 28 33 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3674 ordered_query2230
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1153 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1137_1836 :
    rowColumnCheck integerGrams directData pair1137 1836 = true := by
  apply row_decoded_column integerGrams directData pair1137 pair1836
    1836 pair_query1836.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1137 pair1836
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1137 pair1836
      19 54 37 60 0
      0 0 0 0
      pair_query1137.permutations pair_query1836.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1137 pair1836
        1137 1836 145 2 5 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1137 pair_query1836
        holo_map145 holo_dim2 holo_nums2
        entry_holo2_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 37 60 54
        131 3 2 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1310 ordered_query4074
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 60 37 54
        18 2 4 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1333 ordered_query2533
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 37 60 19
        18 2 21 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3655 ordered_query4039
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0601 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 60 37 19
        131 3 15 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3678 ordered_query2498
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0277 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1137_1864 :
    rowColumnCheck integerGrams directData pair1137 1864 = true := by
  apply row_decoded_column integerGrams directData pair1137 pair1864
    1864 pair_query1864.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1137 pair1864
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1137 pair1864
      19 54 38 59 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1137.permutations pair_query1864.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1137 pair1864
        1137 1864 145 2 5 13 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1137 pair_query1864
        holo_map145 holo_dim2 holo_nums2
        entry_holo2_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 38 59 54
        139 3 4 16 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1311 ordered_query4007
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 59 38 54
        26 3 4 16 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1332 ordered_query2600
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 38 59 19
        26 3 15 9 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3656 ordered_query3972
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0279 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 59 38 19
        139 3 15 9 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3677 ordered_query2565
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0279 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1137_1891 :
    rowColumnCheck integerGrams directData pair1137 1891 = true := by
  apply row_decoded_column integerGrams directData pair1137 pair1891
    1891 pair_query1891.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1137 pair1891
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1137 pair1891
      19 54 39 58 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1137.permutations pair_query1891.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1137 pair1891
        1137 1891 145 2 5 12 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1137 pair_query1891
        holo_map145 holo_dim2 holo_nums2
        entry_holo2_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 39 58 54
        11 3 4 16 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1312 ordered_query3940
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 58 39 54
        154 3 4 16 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1331 ordered_query2667
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 39 58 19
        154 3 15 9 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3657 ordered_query3905
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0279 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 58 39 19
        11 3 15 9 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3676 ordered_query2632
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0279 (by decide +kernel))
  · exact scalar063_02

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1137_1917 :
    rowColumnCheck integerGrams directData pair1137 1917 = true := by
  apply row_decoded_column integerGrams directData pair1137 pair1917
    1917 pair_query1917.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1137 pair1917
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1137 pair1917
      19 54 40 57 0
      0 0 0 0
      pair_query1137.permutations pair_query1917.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1137 pair1917
        1137 1917 145 2 5 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1137 pair_query1917
        holo_map145 holo_dim2 holo_nums2
        entry_holo2_0081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 40 57 54
        3 2 4 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1313 ordered_query3873
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 57 40 54
        146 3 2 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1330 ordered_query2734
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 40 57 19
        146 3 15 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3658 ordered_query3838
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0277 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 57 40 19
        3 2 21 13 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3675 ordered_query2699
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0601 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1138_0251 :
    rowColumnCheck integerGrams directData pair1138 251 = true := by
  apply row_decoded_column integerGrams directData pair1138 pair0251
    251 pair_query0251.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1138 pair0251
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1138 pair0251
      19 55 3 56 0
      0 0 0 0
      pair_query1138.permutations pair_query0251.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1138 pair0251
        1138 251 177 3 6 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1138 pair_query0251
        holo_map177 holo_dim3 holo_nums3
        entry_holo3_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 3 56 55
        2 1 13 38 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1276 ordered_query3807
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0558 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 56 3 55
        179 3 5 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1329 ordered_query0256
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0090 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 3 56 19
        179 3 11 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3688 ordered_query3771
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0211 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 56 3 19
        2 1 28 3 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3741 ordered_query0220
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1123 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1138_1138 :
    rowColumnCheck integerGrams directData pair1138 1138 = true := by
  apply row_decoded_column integerGrams directData pair1138 pair1138
    1138 pair_query1138.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1138 pair1138
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1138 pair1138
      19 55 19 55 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1138.permutations pair_query1138.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1138 pair1138
        1138 1138 177 3 6 6 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1138 pair_query1138
        holo_map177 holo_dim3 holo_nums3
        entry_holo3_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 19 55 55
        0 0 19 55 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1292 ordered_query3740
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1328 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 55 19 55
        177 3 6 6 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1328 ordered_query1328
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 19 55 19
        177 3 12 12 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3704 ordered_query3704
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 55 19 19
        0 0 55 19 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3740 ordered_query1292
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3704 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1138_1445 :
    rowColumnCheck integerGrams directData pair1138 1445 = true := by
  apply row_decoded_column integerGrams directData pair1138 pair1445
    1445 pair_query1445.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1138 pair1445
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1138 pair1445
      19 55 26 54 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query1138.permutations pair_query1445.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1138 pair1445
        1138 1445 177 3 6 5 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1138 pair_query1445
        holo_map177 holo_dim3 holo_nums3
        entry_holo3_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 26 54 55
        32 1 33 38 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1299 ordered_query3673
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1358 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 54 26 55
        145 2 5 6 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1327 ordered_query1797
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 26 54 19
        145 2 15 14 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3711 ordered_query3637
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0434 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 54 26 19
        32 1 28 23 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3739 ordered_query1761
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1143 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_1138_1595 :
    rowColumnCheck integerGrams directData pair1138 1595 = true := by
  apply row_decoded_column integerGrams directData pair1138 pair1595
    1595 pair_query1595.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1138 pair1595
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1138 pair1595
      19 55 30 50 0
      0 0 0 0
      pair_query1138.permutations pair_query1595.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1138 pair1595
        1138 1595 177 3 6 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1138 pair_query1595
        holo_map177 holo_dim3 holo_nums3
        entry_holo3_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 30 50 55
        162 2 21 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1303 ordered_query3405
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0594 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 50 30 55
        19 2 4 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1323 ordered_query2065
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 30 50 19
        19 2 18 13 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3715 ordered_query3369
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0517 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 50 30 19
        162 2 15 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3735 ordered_query2029
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0444 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1138_1630 :
    rowColumnCheck integerGrams directData pair1138 1630 = true := by
  apply row_decoded_column integerGrams directData pair1138 pair1630
    1630 pair_query1630.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1138 pair1630
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1138 pair1630
      19 55 31 49 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1138.permutations pair_query1630.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1138 pair1630
        1138 1630 177 3 6 4 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1138 pair_query1630
        holo_map177 holo_dim3 holo_nums3
        entry_holo3_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 31 49 55
        170 2 23 6 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1304 ordered_query3338
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0650 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 49 31 55
        27 3 4 6 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1322 ordered_query2132
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 31 49 19
        27 3 12 9 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3716 ordered_query3302
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 49 31 19
        170 2 15 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3734 ordered_query2096
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0446 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1138_1664 :
    rowColumnCheck integerGrams directData pair1138 1664 = true := by
  apply row_decoded_column integerGrams directData pair1138 pair1664
    1664 pair_query1664.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1138 pair1664
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1138 pair1664
      19 55 32 48 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1138.permutations pair_query1664.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1138 pair1664
        1138 1664 177 3 6 3 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1138 pair_query1664
        holo_map177 holo_dim3 holo_nums3
        entry_holo3_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 32 48 55
        42 2 23 6 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1305 ordered_query3271
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0650 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 48 32 55
        155 3 4 6 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1321 ordered_query2199
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 32 48 19
        155 3 12 9 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3717 ordered_query3235
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 48 32 19
        42 2 15 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3733 ordered_query2163
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0446 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1138_1697 :
    rowColumnCheck integerGrams directData pair1138 1697 = true := by
  apply row_decoded_column integerGrams directData pair1138 pair1697
    1697 pair_query1697.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1138 pair1697
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1138 pair1697
      19 55 33 47 0
      0 0 0 0
      pair_query1138.permutations pair_query1697.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1138 pair1697
        1138 1697 177 3 6 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1138 pair_query1697
        holo_map177 holo_dim3 holo_nums3
        entry_holo3_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 33 47 55
        34 1 23 8 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1306 ordered_query3204
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0928 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 47 33 55
        147 3 2 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1320 ordered_query2266
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 33 47 19
        147 3 12 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3718 ordered_query3168
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0223 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 47 33 19
        34 1 18 33 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3732 ordered_query2230
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0753 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1138_1926 :
    rowColumnCheck integerGrams directData pair1138 1926 = true := by
  apply row_decoded_column integerGrams directData pair1138 pair1926
    1926 pair_query1926.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1138 pair1926
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1138 pair1926
      19 55 40 66 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1138.permutations pair_query1926.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1138 pair1926
        1138 1926 177 3 6 7 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1138 pair_query1926
        holo_map177 holo_dim3 holo_nums3
        entry_holo3_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 40 66 55
        3 2 4 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1313 ordered_query4477
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 66 40 55
        178 3 5 16 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1339 ordered_query2735
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0106 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 40 66 19
        178 3 15 13 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3725 ordered_query4441
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0283 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 66 40 19
        3 2 22 13 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3751 ordered_query2699
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0629 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1138_2061 :
    rowColumnCheck integerGrams directData pair1138 2061 = true := by
  apply row_decoded_column integerGrams directData pair1138 pair2061
    2061 pair_query2061.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1138 pair2061
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1138 pair2061
      19 55 46 60 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query1138.permutations pair_query2061.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1138 pair2061
        1138 2061 177 3 6 8 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1138 pair_query2061
        holo_map177 holo_dim3 holo_nums3
        entry_holo3_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 46 60 55
        163 3 5 16 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1319 ordered_query4075
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0106 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 60 46 55
        18 2 4 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1333 ordered_query3137
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 46 60 19
        18 2 22 13 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3731 ordered_query4039
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0629 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 60 46 19
        163 3 15 13 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3745 ordered_query3101
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0283 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_1139_0250 :
    rowColumnCheck integerGrams directData pair1139 250 = true := by
  apply row_decoded_column integerGrams directData pair1139 pair0250
    250 pair_query0250.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1139 pair0250
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1139 pair0250
      19 56 3 55 0
      0 0 0 0
      pair_query1139.permutations pair_query0250.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1139 pair0250
        1139 250 179 3 5 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1139 pair_query0250
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 3 55 56
        2 1 13 28 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1276 ordered_query3741
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0548 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 55 3 56
        177 3 6 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1328 ordered_query0257
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0108 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 3 55 19
        177 3 11 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3755 ordered_query3704
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0210 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 55 3 19
        2 1 38 3 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3807 ordered_query0220
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1523 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1139_1139 :
    rowColumnCheck integerGrams directData pair1139 1139 = true := by
  apply row_decoded_column integerGrams directData pair1139 pair1139
    1139 pair_query1139.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1139 pair1139
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1139 pair1139
      19 56 19 56 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1139.permutations pair_query1139.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1139 pair1139
        1139 1139 179 3 5 5 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1139 pair_query1139
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 19 56 56
        0 0 19 56 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1292 ordered_query3808
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1329 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 56 19 56
        179 3 5 5 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1329 ordered_query1329
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0095 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 19 56 19
        179 3 13 13 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3771 ordered_query3771
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 56 19 19
        0 0 56 19 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3808 ordered_query1292
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3771 (by decide +kernel))
  · exact scalar056_13

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1139_1315 :
    rowColumnCheck integerGrams directData pair1139 1315 = true := by
  apply row_decoded_column integerGrams directData pair1139 pair1315
    1315 pair_query1315.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1139 pair1315
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1139 pair1315
      19 56 23 50 0
      0 0 0 0
      pair_query1139.permutations pair_query1315.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1139 pair1315
        1139 1315 179 3 5 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1139 pair_query1315
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 23 50 56
        160 2 25 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1296 ordered_query3406
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0706 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 50 23 56
        19 2 4 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1323 ordered_query1597
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0120 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 23 50 19
        19 2 19 13 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3775 ordered_query3369
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0545 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 50 23 19
        160 2 15 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3802 ordered_query1560
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0440 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1139_1357 :
    rowColumnCheck integerGrams directData pair1139 1357 = true := by
  apply row_decoded_column integerGrams directData pair1139 pair1357
    1357 pair_query1357.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1139 pair1357
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1139 pair1357
      19 56 24 49 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1139.permutations pair_query1357.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1139 pair1357
        1139 1357 179 3 5 4 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1139 pair_query1357
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 24 49 56
        168 2 27 6 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1297 ordered_query3339
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0762 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 49 24 56
        27 3 4 5 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1322 ordered_query1664
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 24 49 19
        27 3 13 9 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3776 ordered_query3302
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0243 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 49 24 19
        168 2 15 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3801 ordered_query1627
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0442 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1139_1398 :
    rowColumnCheck integerGrams directData pair1139 1398 = true := by
  apply row_decoded_column integerGrams directData pair1139 pair1398
    1398 pair_query1398.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1139 pair1398
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1139 pair1398
      19 56 25 48 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1139.permutations pair_query1398.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1139 pair1398
        1139 1398 179 3 5 3 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1139 pair_query1398
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 25 48 56
        40 2 27 6 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1298 ordered_query3272
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0762 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 48 25 56
        155 3 4 5 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1321 ordered_query1731
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 25 48 19
        155 3 13 9 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3777 ordered_query3235
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0243 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 48 25 19
        40 2 15 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3800 ordered_query1694
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0442 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1139_1438 :
    rowColumnCheck integerGrams directData pair1139 1438 = true := by
  apply row_decoded_column integerGrams directData pair1139 pair1438
    1438 pair_query1438.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1139 pair1438
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1139 pair1438
      19 56 26 47 0
      0 0 0 0
      pair_query1139.permutations pair_query1438.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1139 pair1438
        1139 1438 179 3 5 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1139 pair_query1438
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 26 47 56
        32 1 33 8 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1299 ordered_query3205
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1328 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 47 26 56
        147 3 2 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1320 ordered_query1798
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 26 47 19
        147 3 13 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3778 ordered_query3168
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0241 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 47 26 19
        32 1 18 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3799 ordered_query1761
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0743 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1139_1704 :
    rowColumnCheck integerGrams directData pair1139 1704 = true := by
  apply row_decoded_column integerGrams directData pair1139 pair1704
    1704 pair_query1704.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1139 pair1704
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1139 pair1704
      19 56 33 54 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query1139.permutations pair_query1704.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1139 pair1704
        1139 1704 179 3 5 6 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1139 pair_query1704
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 33 54 56
        34 1 23 28 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1306 ordered_query3674
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0948 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 54 33 56
        145 2 5 7 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1327 ordered_query2267
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 33 54 19
        145 2 16 14 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3785 ordered_query3637
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0462 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 54 33 19
        34 1 38 33 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3806 ordered_query2230
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1553 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_1139_1925 :
    rowColumnCheck integerGrams directData pair1139 1925 = true := by
  apply row_decoded_column integerGrams directData pair1139 pair1925
    1925 pair_query1925.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1139 pair1925
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1139 pair1925
      19 56 40 65 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1139.permutations pair_query1925.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1139 pair1925
        1139 1925 179 3 5 7 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1139 pair_query1925
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 40 65 56
        3 2 4 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1313 ordered_query4411
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 65 40 56
        176 3 6 16 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1338 ordered_query2736
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 40 65 19
        176 3 15 12 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3792 ordered_query4374
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0282 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 65 40 19
        3 2 23 13 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3817 ordered_query2699
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0657 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1139_2040 :
    rowColumnCheck integerGrams directData pair1139 2040 = true := by
  apply row_decoded_column integerGrams directData pair1139 pair2040
    2040 pair_query2040.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1139 pair2040
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1139 pair2040
      19 56 45 60 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query1139.permutations pair_query2040.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1139 pair2040
        1139 2040 179 3 5 8 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1139 pair_query2040
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 45 60 56
        161 3 6 16 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1318 ordered_query4076
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 60 45 56
        18 2 4 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1333 ordered_query3071
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 45 60 19
        18 2 23 13 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3797 ordered_query4039
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0657 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 60 45 19
        161 3 15 12 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3812 ordered_query3034
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0282 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_1140_0259 :
    rowColumnCheck integerGrams directData pair1140 259 = true := by
  apply row_decoded_column integerGrams directData pair1140 pair0259
    259 pair_query0259.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1140 pair0259
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1140 pair0259
      19 57 3 64 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query1140.permutations pair_query0259.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1140 pair0259
        1140 259 146 3 2 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1140 pair_query0259
        holo_map146 holo_dim3 holo_nums3
        entry_holo3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 3 64 57
        2 1 13 19 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1276 ordered_query4345
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0539 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 64 3 57
        144 2 5 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1337 ordered_query0258
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 3 64 19
        144 2 10 14 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3822 ordered_query4307
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0294 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 64 3 19
        2 1 9 3 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query3883 ordered_query0220
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0363 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_1140_0996 :
    rowColumnCheck integerGrams directData pair1140 996 = true := by
  apply row_decoded_column integerGrams directData pair1140 pair0996
    996 pair_query0996.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1140 pair0996
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1140 pair0996
      19 57 16 60 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query1140.permutations pair_query0996.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1140 pair0996
        1140 996 146 3 2 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1140 pair_query0996
        holo_map146 holo_dim3 holo_nums3
        entry_holo3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 16 60 57
        128 1 14 19 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1289 ordered_query4077
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0579 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 60 16 57
        18 2 4 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1333 ordered_query1129
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 16 60 19
        18 2 10 13 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3835 ordered_query4039
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0293 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 60 16 19
        128 1 9 4 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query3879 ordered_query1091
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0364 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_1140_1045 :
    rowColumnCheck integerGrams directData pair1140 1045 = true := by
  apply row_decoded_column integerGrams directData pair1140 pair1045
    1045 pair_query1045.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1140 pair1045
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1140 pair1045
      19 57 17 59 0
      0 0 0 0
      pair_query1140.permutations pair_query1045.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1140 pair1045
        1140 1045 146 3 2 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1140 pair_query1045
        holo_map146 holo_dim3 holo_nums3
        entry_holo3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 17 59 57
        136 1 34 19 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1290 ordered_query4010
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1379 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 59 17 57
        26 3 4 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1332 ordered_query1196
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 17 59 19
        26 3 7 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3836 ordered_query3972
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 59 17 19
        136 1 9 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3878 ordered_query1158
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0384 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1140_1093 :
    rowColumnCheck integerGrams directData pair1140 1093 = true := by
  apply row_decoded_column integerGrams directData pair1140 pair1093
    1093 pair_query1093.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1140 pair1093
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1140 pair1093
      19 57 18 58 0
      0 0 0 0
      pair_query1140.permutations pair_query1093.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1140 pair1093
        1140 1093 146 3 2 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1140 pair_query1093
        holo_map146 holo_dim3 holo_nums3
        entry_holo3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 18 58 57
        8 1 34 19 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1291 ordered_query3943
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1379 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 58 18 57
        154 3 4 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1331 ordered_query1263
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 18 58 19
        154 3 7 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3837 ordered_query3905
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 58 18 19
        8 1 9 24 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3877 ordered_query1225
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0384 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1140_1140 :
    rowColumnCheck integerGrams directData pair1140 1140 = true := by
  apply row_decoded_column integerGrams directData pair1140 pair1140
    1140 pair_query1140.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1140 pair1140
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1140 pair1140
      19 57 19 57 199164090613591000243996319670
      (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560)
      pair_query1140.permutations pair_query1140.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1140 pair1140
        1140 1140 146 3 2 2 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query1140 pair_query1140
        holo_map146 holo_dim3 holo_nums3
        entry_holo3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 19 57 57
        0 0 19 57 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1292 ordered_query3876
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1330 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 57 19 57
        146 3 2 2 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query1330 ordered_query1330
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 19 57 19
        146 3 7 7 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query3838 ordered_query3838
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 57 19 19
        0 0 57 19 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3876 ordered_query1292
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3838 (by decide +kernel))
  · exact scalar036_03

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1140_1457 :
    rowColumnCheck integerGrams directData pair1140 1457 = true := by
  apply row_decoded_column integerGrams directData pair1140 pair1457
    1457 pair_query1457.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1140 pair1457
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1140 pair1457
      19 57 26 66 0
      0 0 0 0
      pair_query1140.permutations pair_query1457.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1140 pair1457
        1140 1457 146 3 2 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1140 pair_query1457
        holo_map146 holo_dim3 holo_nums3
        entry_holo3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 26 66 57
        32 1 33 19 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1299 ordered_query4479
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1339 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 66 26 57
        178 3 5 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1339 ordered_query1799
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 26 66 19
        178 3 7 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3845 ordered_query4441
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 66 26 19
        32 1 9 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3885 ordered_query1761
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0383 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1140_1715 :
    rowColumnCheck integerGrams directData pair1140 1715 = true := by
  apply row_decoded_column integerGrams directData pair1140 pair1715
    1715 pair_query1715.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1140 pair1715
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1140 pair1715
      19 57 33 65 0
      0 0 0 0
      pair_query1140.permutations pair_query1715.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1140 pair1715
        1140 1715 146 3 2 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1140 pair_query1715
        holo_map146 holo_dim3 holo_nums3
        entry_holo3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 33 65 57
        34 1 23 19 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1306 ordered_query4412
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0939 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 65 33 57
        176 3 6 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1338 ordered_query2268
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 33 65 19
        176 3 7 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3852 ordered_query4374
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 65 33 19
        34 1 9 33 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3884 ordered_query2230
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0393 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1140_1914 :
    rowColumnCheck integerGrams directData pair1140 1914 = true := by
  apply row_decoded_column integerGrams directData pair1140 pair1914
    1914 pair_query1914.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1140 pair1914
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1140 pair1914
      19 57 40 54 0
      0 0 0 0
      pair_query1140.permutations pair_query1914.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1140 pair1914
        1140 1914 146 3 2 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1140 pair_query1914
        holo_map146 holo_dim3 holo_nums3
        entry_holo3_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 40 54 57
        3 2 4 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1313 ordered_query3675
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 54 40 57
        145 2 5 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1327 ordered_query2737
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 40 54 19
        145 2 24 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3859 ordered_query3637
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0686 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 54 40 19
        3 2 24 13 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3873 ordered_query2699
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0685 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1140_2008 :
    rowColumnCheck integerGrams directData pair1140 2008 = true := by
  apply row_decoded_column integerGrams directData pair1140 pair2008
    2008 pair_query2008.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1140 pair2008
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1140 pair2008
      19 57 44 50 0
      0 0 0 0
      pair_query1140.permutations pair_query2008.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1140 pair2008
        1140 2008 146 3 2 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1140 pair_query2008
        holo_map146 holo_dim3 holo_nums3
        entry_holo3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 44 50 57
        129 2 5 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1317 ordered_query3407
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 50 44 57
        19 2 4 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1323 ordered_query3005
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 44 50 19
        19 2 24 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3863 ordered_query3369
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0685 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 50 44 19
        129 2 24 14 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3869 ordered_query2967
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0686 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1141_0195 :
    rowColumnCheck integerGrams directData pair1141 195 = true := by
  apply row_decoded_column integerGrams directData pair1141 pair0195
    195 pair_query0195.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1141 pair0195
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1141 pair0195
      19 58 2 64 0
      0 0 0 0
      pair_query1141.permutations pair_query0195.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1141 pair0195
        1141 195 154 3 4 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1141 pair_query0195
        holo_map154 holo_dim3 holo_nums3
        entry_holo3_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 2 64 58
        10 2 19 16 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1275 ordered_query4346
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0548 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 64 2 58
        144 2 5 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1337 ordered_query0192
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 2 64 19
        144 2 19 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3888 ordered_query4307
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0546 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 64 2 19
        10 2 7 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3950 ordered_query0153
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0204 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1141_0995 :
    rowColumnCheck integerGrams directData pair1141 995 = true := by
  apply row_decoded_column integerGrams directData pair1141 pair0995
    995 pair_query0995.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1141 pair0995
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1141 pair0995
      19 58 16 59 0
      0 0 0 0
      pair_query1141.permutations pair_query0995.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1141 pair0995
        1141 995 154 3 4 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1141 pair_query0995
        holo_map154 holo_dim3 holo_nums3
        entry_holo3_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 16 59 58
        128 1 14 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1289 ordered_query4011
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0589 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 59 16 58
        26 3 4 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1332 ordered_query1130
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 16 59 19
        26 3 8 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3902 ordered_query3972
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 59 16 19
        128 1 39 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3945 ordered_query1091
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1564 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1141_1046 :
    rowColumnCheck integerGrams directData pair1141 1046 = true := by
  apply row_decoded_column integerGrams directData pair1141 pair1046
    1046 pair_query1046.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1141 pair1046
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1141 pair1046
      19 58 17 60 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query1141.permutations pair_query1046.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1141 pair1046
        1141 1046 154 3 4 3 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1141 pair_query1046
        holo_map154 holo_dim3 holo_nums3
        entry_holo3_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 17 60 58
        136 1 34 39 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1290 ordered_query4078
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1399 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 60 17 58
        18 2 4 2 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1333 ordered_query1197
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 17 60 19
        18 2 11 13 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3903 ordered_query4039
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0321 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 60 17 19
        136 1 29 24 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3946 ordered_query1158
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1184 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_1141_1092 :
    rowColumnCheck integerGrams directData pair1141 1092 = true := by
  apply row_decoded_column integerGrams directData pair1141 pair1092
    1092 pair_query1092.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1141 pair1092
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1141 pair1092
      19 58 18 57 0
      0 0 0 0
      pair_query1141.permutations pair_query1092.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1141 pair1092
        1141 1092 154 3 4 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1141 pair_query1092
        holo_map154 holo_dim3 holo_nums3
        entry_holo3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 18 57 58
        8 1 34 9 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1291 ordered_query3877
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1369 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 57 18 58
        146 3 2 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1330 ordered_query1264
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 18 57 19
        146 3 10 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3904 ordered_query3838
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 57 18 19
        8 1 19 24 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3943 ordered_query1225
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0784 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1141_1141 :
    rowColumnCheck integerGrams directData pair1141 1141 = true := by
  apply row_decoded_column integerGrams directData pair1141 pair1141
    1141 pair_query1141.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1141 pair1141
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1141 pair1141
      19 58 19 58 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1141.permutations pair_query1141.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1141 pair1141
        1141 1141 154 3 4 4 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1141 pair_query1141
        holo_map154 holo_dim3 holo_nums3
        entry_holo3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 19 58 58
        0 0 19 58 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1292 ordered_query3944
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1331 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 58 19 58
        154 3 4 4 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1331 ordered_query1331
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 19 58 19
        154 3 9 9 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3905 ordered_query3905
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 58 19 19
        0 0 58 19 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3944 ordered_query1292
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3905 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1141_1416 :
    rowColumnCheck integerGrams directData pair1141 1416 = true := by
  apply row_decoded_column integerGrams directData pair1141 pair1416
    1416 pair_query1416.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1141 pair1416
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1141 pair1416
      19 58 25 66 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1141.permutations pair_query1416.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1141 pair1416
        1141 1416 154 3 4 5 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1141 pair_query1416
        holo_map154 holo_dim3 holo_nums3
        entry_holo3_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 25 66 58
        40 2 27 16 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1298 ordered_query4480
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0772 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 66 25 58
        178 3 5 3 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1339 ordered_query1733
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 25 66 19
        178 3 10 13 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3911 ordered_query4441
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 66 25 19
        40 2 7 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3952 ordered_query1694
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0218 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1141_1681 :
    rowColumnCheck integerGrams directData pair1141 1681 = true := by
  apply row_decoded_column integerGrams directData pair1141 pair1681
    1681 pair_query1681.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1141 pair1681
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1141 pair1681
      19 58 32 65 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1141.permutations pair_query1681.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1141 pair1681
        1141 1681 154 3 4 6 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1141 pair_query1681
        holo_map154 holo_dim3 holo_nums3
        entry_holo3_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 32 65 58
        42 2 23 16 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1305 ordered_query4413
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0660 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 65 32 58
        176 3 6 3 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1338 ordered_query2202
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0111 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 32 65 19
        176 3 10 12 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3918 ordered_query4374
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 65 32 19
        42 2 7 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3951 ordered_query2163
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0222 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1141_1887 :
    rowColumnCheck integerGrams directData pair1141 1887 = true := by
  apply row_decoded_column integerGrams directData pair1141 pair1887
    1887 pair_query1887.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1141 pair1887
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1141 pair1887
      19 58 39 54 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query1141.permutations pair_query1887.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1141 pair1887
        1141 1887 154 3 4 8 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1141 pair_query1887
        holo_map154 holo_dim3 holo_nums3
        entry_holo3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 39 54 58
        11 3 4 15 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1312 ordered_query3676
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 54 39 58
        145 2 5 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1327 ordered_query2671
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 39 54 19
        145 2 27 14 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3925 ordered_query3637
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0770 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 54 39 19
        11 3 16 9 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3940 ordered_query2632
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0297 (by decide +kernel))
  · exact scalar056_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1141_2007 :
    rowColumnCheck integerGrams directData pair1141 2007 = true := by
  apply row_decoded_column integerGrams directData pair1141 pair2007
    2007 pair_query2007.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1141 pair2007
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1141 pair2007
      19 58 44 49 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1141.permutations pair_query2007.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1141 pair2007
        1141 2007 154 3 4 7 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1141 pair_query2007
        holo_map154 holo_dim3 holo_nums3
        entry_holo3_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 44 49 58
        129 2 5 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1317 ordered_query3341
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 49 44 58
        27 3 4 15 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1322 ordered_query3006
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 44 49 19
        27 3 16 9 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3930 ordered_query3302
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0297 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 49 44 19
        129 2 27 14 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3935 ordered_query2967
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0770 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1142_0130 :
    rowColumnCheck integerGrams directData pair1142 130 = true := by
  apply row_decoded_column integerGrams directData pair1142 pair0130
    130 pair_query0130.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1142 pair0130
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1142 pair0130
      19 59 1 64 0
      0 0 0 0
      pair_query1142.permutations pair_query0130.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1142 pair0130
        1142 130 26 3 4 0 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1142 pair_query0130
        holo_map026 holo_dim3 holo_nums3
        entry_holo3_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 1 64 59
        138 2 19 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1274 ordered_query4347
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0548 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 64 1 59
        144 2 5 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1337 ordered_query0126
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 1 64 19
        144 2 18 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3954 ordered_query4307
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0518 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 64 1 19
        138 2 7 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4017 ordered_query0086
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0204 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1142_0994 :
    rowColumnCheck integerGrams directData pair1142 994 = true := by
  apply row_decoded_column integerGrams directData pair1142 pair0994
    994 pair_query0994.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1142 pair0994
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1142 pair0994
      19 59 16 58 0
      0 0 0 0
      pair_query1142.permutations pair_query0994.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1142 pair0994
        1142 994 26 3 4 1 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1142 pair_query0994
        holo_map026 holo_dim3 holo_nums3
        entry_holo3_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 16 58 59
        128 1 14 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1289 ordered_query3945
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0599 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 58 16 59
        154 3 4 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1331 ordered_query1131
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 16 58 19
        154 3 8 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3969 ordered_query3905
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 58 16 19
        128 1 29 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4011 ordered_query1091
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1164 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1142_1043 :
    rowColumnCheck integerGrams directData pair1142 1043 = true := by
  apply row_decoded_column integerGrams directData pair1142 pair1043
    1043 pair_query1043.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1142 pair1043
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1142 pair1043
      19 59 17 57 0
      0 0 0 0
      pair_query1142.permutations pair_query1043.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1142 pair1043
        1142 1043 26 3 4 2 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1142 pair_query1043
        holo_map026 holo_dim3 holo_nums3
        entry_holo3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 17 57 59
        136 1 34 9 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1290 ordered_query3878
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1369 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 57 17 59
        146 3 2 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1330 ordered_query1198
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 17 57 19
        146 3 9 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3970 ordered_query3838
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 57 17 19
        136 1 19 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4010 ordered_query1158
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0784 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1142_1095 :
    rowColumnCheck integerGrams directData pair1142 1095 = true := by
  apply row_decoded_column integerGrams directData pair1142 pair1095
    1095 pair_query1095.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1142 pair1095
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1142 pair1095
      19 59 18 60 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query1142.permutations pair_query1095.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1142 pair1095
        1142 1095 26 3 4 3 9
        1 1 (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1142 pair_query1095
        holo_map026 holo_dim3 holo_nums3
        entry_holo3_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 18 60 59
        8 1 34 39 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1291 ordered_query4079
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1399 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 60 18 59
        18 2 4 3 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1333 ordered_query1265
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 18 60 19
        18 2 12 13 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3971 ordered_query4039
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0349 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 60 18 19
        8 1 29 24 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4013 ordered_query1225
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1184 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_1142_1142 :
    rowColumnCheck integerGrams directData pair1142 1142 = true := by
  apply row_decoded_column integerGrams directData pair1142 pair1142
    1142 pair_query1142.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1142 pair1142
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1142 pair1142
      19 59 19 59 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1142.permutations pair_query1142.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1142 pair1142
        1142 1142 26 3 4 4 9
        1 1 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1142 pair_query1142
        holo_map026 holo_dim3 holo_nums3
        entry_holo3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 19 59 59
        0 0 19 59 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1292 ordered_query4012
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1332 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 59 19 59
        26 3 4 4 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1332 ordered_query1332
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 19 59 19
        26 3 9 9 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3972 ordered_query3972
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 59 19 19
        0 0 59 19 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4012 ordered_query1292
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3972 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1142_1374 :
    rowColumnCheck integerGrams directData pair1142 1374 = true := by
  apply row_decoded_column integerGrams directData pair1142 pair1374
    1374 pair_query1374.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1142 pair1374
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1142 pair1374
      19 59 24 66 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1142.permutations pair_query1374.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1142 pair1374
        1142 1374 26 3 4 5 9
        1 1 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1142 pair_query1374
        holo_map026 holo_dim3 holo_nums3
        entry_holo3_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 24 66 59
        168 2 27 16 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1297 ordered_query4481
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0772 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 66 24 59
        178 3 5 4 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1339 ordered_query1667
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 24 66 19
        178 3 9 13 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3977 ordered_query4441
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 66 24 19
        168 2 7 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4019 ordered_query1627
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0218 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1142_1646 :
    rowColumnCheck integerGrams directData pair1142 1646 = true := by
  apply row_decoded_column integerGrams directData pair1142 pair1646
    1646 pair_query1646.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1142 pair1646
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1142 pair1646
      19 59 31 65 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1142.permutations pair_query1646.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1142 pair1646
        1142 1646 26 3 4 6 9
        1 1 (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1142 pair_query1646
        holo_map026 holo_dim3 holo_nums3
        entry_holo3_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 31 65 59
        170 2 23 16 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1304 ordered_query4414
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0660 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 65 31 59
        176 3 6 4 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1338 ordered_query2136
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 31 65 19
        176 3 9 12 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3984 ordered_query4374
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 65 31 19
        170 2 7 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4018 ordered_query2096
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0222 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1142_1859 :
    rowColumnCheck integerGrams directData pair1142 1859 = true := by
  apply row_decoded_column integerGrams directData pair1142 pair1859
    1859 pair_query1859.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1142 pair1859
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1142 pair1859
      19 59 38 54 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query1142.permutations pair_query1859.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1142 pair1859
        1142 1859 26 3 4 8 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1142 pair_query1859
        holo_map026 holo_dim3 holo_nums3
        entry_holo3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 38 54 59
        139 3 4 15 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1311 ordered_query3677
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 54 38 59
        145 2 5 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1327 ordered_query2605
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 38 54 19
        145 2 26 14 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3991 ordered_query3637
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0742 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 54 38 19
        139 3 16 9 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4007 ordered_query2565
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0297 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_1142_2006 :
    rowColumnCheck integerGrams directData pair1142 2006 = true := by
  apply row_decoded_column integerGrams directData pair1142 pair2006
    2006 pair_query2006.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1142 pair2006
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1142 pair2006
      19 59 44 48 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1142.permutations pair_query2006.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1142 pair2006
        1142 2006 26 3 4 7 9
        1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1142 pair_query2006
        holo_map026 holo_dim3 holo_nums3
        entry_holo3_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 44 48 59
        129 2 5 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1317 ordered_query3275
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 48 44 59
        155 3 4 15 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1321 ordered_query3007
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 44 48 19
        155 3 16 9 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3997 ordered_query3235
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0297 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 48 44 19
        129 2 26 14 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4001 ordered_query2967
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0742 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1143_0064 :
    rowColumnCheck integerGrams directData pair1143 64 = true := by
  apply row_decoded_column integerGrams directData pair1143 pair0064
    64 pair_query0064.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1143 pair0064
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1143 pair0064
      19 60 0 64 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query1143.permutations pair_query0064.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1143 pair0064
        1143 64 18 2 4 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query1143 pair_query0064
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 0 64 60
        130 2 17 16 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query1273 ordered_query4348
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0492 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 64 0 60
        144 2 5 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query1337 ordered_query0060
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 0 64 19
        144 2 17 14 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query4020 ordered_query4307
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0490 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 64 0 19
        130 2 7 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query4084 ordered_query0019
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0196 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_1143_0993 :
    rowColumnCheck integerGrams directData pair1143 993 = true := by
  apply row_decoded_column integerGrams directData pair1143 pair0993
    993 pair_query0993.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1143 pair0993
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1143 pair0993
      19 60 16 57 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query1143.permutations pair_query0993.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1143 pair0993
        1143 993 18 2 4 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query1143 pair_query0993
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 16 57 60
        128 1 14 9 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1289 ordered_query3879
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0569 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 57 16 60
        146 3 2 1 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1330 ordered_query1132
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 16 57 19
        146 3 8 7 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query4036 ordered_query3838
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 57 16 19
        128 1 19 4 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query4077 ordered_query1091
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0764 (by decide +kernel))
  · exact scalar063_03

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1143_1044 :
    rowColumnCheck integerGrams directData pair1143 1044 = true := by
  apply row_decoded_column integerGrams directData pair1143 pair1044
    1044 pair_query1044.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1143 pair1044
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1143 pair1044
      19 60 17 58 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1143.permutations pair_query1044.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1143 pair1044
        1143 1044 18 2 4 2 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1143 pair_query1044
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 17 58 60
        136 1 34 29 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1290 ordered_query3946
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1389 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 58 17 60
        154 3 4 3 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1331 ordered_query1199
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 17 58 19
        154 3 10 9 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query4037 ordered_query3905
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 58 17 19
        136 1 39 24 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query4078 ordered_query1158
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1584 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1143_1094 :
    rowColumnCheck integerGrams directData pair1143 1094 = true := by
  apply row_decoded_column integerGrams directData pair1143 pair1094
    1094 pair_query1094.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1143 pair1094
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1143 pair1094
      19 60 18 59 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1143.permutations pair_query1094.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1143 pair1094
        1143 1094 18 2 4 3 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1143 pair_query1094
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 18 59 60
        8 1 34 29 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1291 ordered_query4013
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1389 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 59 18 60
        26 3 4 3 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1332 ordered_query1266
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 18 59 19
        26 3 10 9 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query4038 ordered_query3972
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 59 18 19
        8 1 39 24 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query4079 ordered_query1225
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1584 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1143_1143 :
    rowColumnCheck integerGrams directData pair1143 1143 = true := by
  apply row_decoded_column integerGrams directData pair1143 pair1143
    1143 pair_query1143.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1143 pair1143
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1143 pair1143
      19 60 19 60 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query1143.permutations pair_query1143.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1143 pair1143
        1143 1143 18 2 4 4 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query1143 pair_query1143
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 19 60 60
        0 0 19 60 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query1292 ordered_query4080
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1333 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 60 19 60
        18 2 4 4 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query1333 ordered_query1333
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 19 60 19
        18 2 13 13 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query4039 ordered_query4039
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0377 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 60 19 19
        0 0 60 19 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query4080 ordered_query1292
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4039 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_1143_1191 :
    rowColumnCheck integerGrams directData pair1143 1191 = true := by
  apply row_decoded_column integerGrams directData pair1143 pair1191
    1191 pair_query1191.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1143 pair1191
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1143 pair1191
      19 60 20 61 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1143.permutations pair_query1191.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1143 pair1191
        1143 1191 18 2 4 5 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1143 pair_query1191
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 20 61 60
        132 2 2 16 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1293 ordered_query4147
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 61 20 60
        150 4 1 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1334 ordered_query1400
        mixed_map150 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 20 61 19
        150 4 3 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query4040 ordered_query4106
        mixed_map150 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 61 20 19
        132 2 7 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query4081 ordered_query1359
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0207 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1143_1238 :
    rowColumnCheck integerGrams directData pair1143 1238 = true := by
  apply row_decoded_column integerGrams directData pair1143 pair1238
    1238 pair_query1238.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1143 pair1238
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1143 pair1238
      19 60 21 62 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1143.permutations pair_query1238.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1143 pair1238
        1143 1238 18 2 4 6 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1143 pair_query1238
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 21 62 60
        196 2 2 16 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1294 ordered_query4214
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 62 21 60
        214 4 1 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1335 ordered_query1467
        mixed_map214 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 21 62 19
        214 4 3 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query4041 ordered_query4173
        mixed_map214 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 62 21 19
        196 2 7 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query4082 ordered_query1426
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0207 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1143_1284 :
    rowColumnCheck integerGrams directData pair1143 1284 = true := by
  apply row_decoded_column integerGrams directData pair1143 pair1284
    1284 pair_query1284.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1143 pair1284
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1143 pair1284
      19 60 22 63 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1143.permutations pair_query1284.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1143 pair1284
        1143 1284 18 2 4 7 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1143 pair_query1284
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 22 63 60
        192 2 2 16 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1295 ordered_query4281
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 63 22 60
        210 4 1 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1336 ordered_query1534
        mixed_map210 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 22 63 19
        210 4 3 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query4042 ordered_query4240
        mixed_map210 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 63 22 19
        192 2 7 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query4083 ordered_query1493
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0207 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1143_1331 :
    rowColumnCheck integerGrams directData pair1143 1331 = true := by
  apply row_decoded_column integerGrams directData pair1143 pair1331
    1331 pair_query1331.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1143 pair1331
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1143 pair1331
      19 60 23 66 0
      0 0 0 0
      pair_query1143.permutations pair_query1331.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1143 pair1331
        1143 1331 18 2 4 8 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1143 pair_query1331
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 23 66 60
        160 2 25 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1296 ordered_query4482
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0716 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 66 23 60
        178 3 5 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1339 ordered_query1601
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 23 66 19
        178 3 8 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4043 ordered_query4441
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 66 23 19
        160 2 7 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4086 ordered_query1560
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0216 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1143_1610 :
    rowColumnCheck integerGrams directData pair1143 1610 = true := by
  apply row_decoded_column integerGrams directData pair1143 pair1610
    1610 pair_query1610.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1143 pair1610
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1143 pair1610
      19 60 30 65 0
      0 0 0 0
      pair_query1143.permutations pair_query1610.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1143 pair1610
        1143 1610 18 2 4 9 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1143 pair_query1610
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 30 65 60
        162 2 21 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1303 ordered_query4415
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0604 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 65 30 60
        176 3 6 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1338 ordered_query2070
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 30 65 19
        176 3 8 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4050 ordered_query4374
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 65 30 19
        162 2 7 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4085 ordered_query2029
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0220 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1143_1830 :
    rowColumnCheck integerGrams directData pair1143 1830 = true := by
  apply row_decoded_column integerGrams directData pair1143 pair1830
    1830 pair_query1830.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1143 pair1830
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1143 pair1830
      19 60 37 54 0
      0 0 0 0
      pair_query1143.permutations pair_query1830.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1143 pair1830
        1143 1830 18 2 4 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1143 pair_query1830
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 37 54 60
        131 3 2 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1310 ordered_query3678
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 54 37 60
        145 2 5 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1327 ordered_query2539
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 37 54 19
        145 2 25 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4057 ordered_query3637
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0714 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 54 37 19
        131 3 16 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4074 ordered_query2498
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0295 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1143_2005 :
    rowColumnCheck integerGrams directData pair1143 2005 = true := by
  apply row_decoded_column integerGrams directData pair1143 pair2005
    2005 pair_query2005.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1143 pair2005
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1143 pair2005
      19 60 44 47 0
      0 0 0 0
      pair_query1143.permutations pair_query2005.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1143 pair2005
        1143 2005 18 2 4 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1143 pair_query2005
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 44 47 60
        129 2 5 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1317 ordered_query3209
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 47 44 60
        147 3 2 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1320 ordered_query3008
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 44 47 19
        147 3 16 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4064 ordered_query3168
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0295 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 47 44 19
        129 2 25 14 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4067 ordered_query2967
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0714 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1143_2036 :
    rowColumnCheck integerGrams directData pair1143 2036 = true := by
  apply row_decoded_column integerGrams directData pair1143 pair2036
    2036 pair_query2036.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1143 pair2036
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1143 pair2036
      19 60 45 56 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1143.permutations pair_query2036.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1143 pair2036
        1143 2036 18 2 4 13 14
        1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1143 pair_query2036
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 45 56 60
        161 3 6 15 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1318 ordered_query3812
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 56 45 60
        179 3 5 15 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1329 ordered_query3075
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 45 56 19
        179 3 16 13 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4065 ordered_query3771
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 56 45 19
        161 3 16 12 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4076 ordered_query3034
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0300 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1143_2056 :
    rowColumnCheck integerGrams directData pair1143 2056 = true := by
  apply row_decoded_column integerGrams directData pair1143 pair2056
    2056 pair_query2056.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1143 pair2056
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1143 pair2056
      19 60 46 55 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1143.permutations pair_query2056.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1143 pair2056
        1143 2056 18 2 4 12 14
        1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1143 pair_query2056
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 46 55 60
        163 3 5 15 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1319 ordered_query3745
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 55 46 60
        177 3 6 15 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1328 ordered_query3142
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 46 55 19
        177 3 16 12 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4066 ordered_query3704
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 55 46 19
        163 3 16 13 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4075 ordered_query3101
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0301 (by decide +kernel))
  · exact scalar063_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1144_0505 :
    rowColumnCheck integerGrams directData pair1144 505 = true := by
  apply row_decoded_column integerGrams directData pair1144 pair0505
    505 pair_query0505.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1144 pair0505
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1144 pair0505
      19 61 7 64 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1144.permutations pair_query0505.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1144 pair0505
        1144 505 150 4 1 0 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1144 pair_query0505
        holo_map150 holo_dim4 holo_nums4
        entry_holo4_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 7 64 61
        6 2 13 16 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1280 ordered_query4349
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0380 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 64 7 61
        144 2 5 2 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1337 ordered_query0530
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 7 64 19
        144 2 11 14 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query4094 ordered_query4307
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 64 7 19
        6 2 7 4 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query4151 ordered_query0488
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0200 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_1144_1144 :
    rowColumnCheck integerGrams directData pair1144 1144 = true := by
  apply row_decoded_column integerGrams directData pair1144 pair1144
    1144 pair_query1144.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1144 pair1144
    23865452385123749400000000000 16 4
    (227743969439625515116029465312 + (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1144 pair1144
      19 61 19 61 227743969439625515116029465312
      13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552
      pair_query1144.permutations pair_query1144.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1144 pair1144
        1144 1144 150 4 1 1 3
        1 1 227743969439625515116029465312 227743969439625515116029465312
        _ _ IntegerQuarticData.holo4 pair_query1144 pair_query1144
        holo_map150 holo_dim4 holo_nums4
        entry_holo4_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 19 61 61
        0 0 19 61 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query1292 ordered_query4148
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1334 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 61 19 61
        150 4 1 1 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query1334 ordered_query1334
        mixed_map150 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 19 61 19
        150 4 4 4 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query4106 ordered_query4106
        mixed_map150 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 61 19 19
        0 0 61 19 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query4148 ordered_query1292
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4106 (by decide +kernel))
  · exact scalar036_04

theorem coefficient_1144_1190 :
    rowColumnCheck integerGrams directData pair1144 1190 = true := by
  apply row_decoded_column integerGrams directData pair1144 pair1190
    1190 pair_query1190.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1144 pair1190
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1144 pair1190
      19 61 20 60 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1144.permutations pair_query1190.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1144 pair1190
        1144 1190 150 4 1 2 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1144 pair_query1190
        holo_map150 holo_dim4 holo_nums4
        entry_holo4_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 20 60 61
        132 2 2 7 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1293 ordered_query4081
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 60 20 61
        18 2 4 5 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1333 ordered_query1401
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 20 60 19
        18 2 14 13 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query4107 ordered_query4039
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0405 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 60 20 19
        132 2 16 11 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query4147 ordered_query1359
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0459 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_1145_0735 :
    rowColumnCheck integerGrams directData pair1145 735 = true := by
  apply row_decoded_column integerGrams directData pair1145 pair0735
    735 pair_query0735.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1145 pair0735
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1145 pair0735
      19 62 11 64 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1145.permutations pair_query0735.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1145 pair0735
        1145 735 214 4 1 0 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1145 pair_query0735
        holo_map214 holo_dim4 holo_nums4
        entry_holo4_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 11 64 62
        70 2 13 16 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1284 ordered_query4350
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0380 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 64 11 62
        144 2 5 3 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1337 ordered_query0799
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 11 64 19
        144 2 12 14 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query4165 ordered_query4307
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0350 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 64 11 19
        70 2 7 4 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query4218 ordered_query0756
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0200 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_1145_1145 :
    rowColumnCheck integerGrams directData pair1145 1145 = true := by
  apply row_decoded_column integerGrams directData pair1145 pair1145
    1145 pair_query1145.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1145 pair1145
    23865452385123749400000000000 16 4
    (227743969439625515116029465312 + (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1145 pair1145
      19 62 19 62 227743969439625515116029465312
      13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552
      pair_query1145.permutations pair_query1145.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1145 pair1145
        1145 1145 214 4 1 1 3
        1 1 227743969439625515116029465312 227743969439625515116029465312
        _ _ IntegerQuarticData.holo4 pair_query1145 pair_query1145
        holo_map214 holo_dim4 holo_nums4
        entry_holo4_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 19 62 62
        0 0 19 62 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query1292 ordered_query4216
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1335 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 62 19 62
        214 4 1 1 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query1335 ordered_query1335
        mixed_map214 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 19 62 19
        214 4 4 4 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query4173 ordered_query4173
        mixed_map214 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 62 19 19
        0 0 62 19 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query4216 ordered_query1292
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4173 (by decide +kernel))
  · exact scalar036_04

theorem coefficient_1145_1236 :
    rowColumnCheck integerGrams directData pair1145 1236 = true := by
  apply row_decoded_column integerGrams directData pair1145 pair1236
    1236 pair_query1236.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1145 pair1236
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1145 pair1236
      19 62 21 60 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1145.permutations pair_query1236.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1145 pair1236
        1145 1236 214 4 1 2 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1145 pair_query1236
        holo_map214 holo_dim4 holo_nums4
        entry_holo4_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 21 60 62
        196 2 2 7 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1294 ordered_query4082
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 60 21 62
        18 2 4 6 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1333 ordered_query1469
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 21 60 19
        18 2 15 13 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query4175 ordered_query4039
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0433 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 60 21 19
        196 2 16 11 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query4214 ordered_query1426
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0459 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_1146_0949 :
    rowColumnCheck integerGrams directData pair1146 949 = true := by
  apply row_decoded_column integerGrams directData pair1146 pair0949
    949 pair_query0949.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1146 pair0949
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1146 pair0949
      19 63 15 64 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1146.permutations pair_query0949.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1146 pair0949
        1146 949 210 4 1 0 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1146 pair_query0949
        holo_map210 holo_dim4 holo_nums4
        entry_holo4_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 15 64 63
        66 2 13 16 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1288 ordered_query4351
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0380 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 64 15 63
        144 2 5 4 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1337 ordered_query1068
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 15 64 19
        144 2 13 14 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query4236 ordered_query4307
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0378 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 64 15 19
        66 2 7 4 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query4285 ordered_query1024
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0200 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_1146_1146 :
    rowColumnCheck integerGrams directData pair1146 1146 = true := by
  apply row_decoded_column integerGrams directData pair1146 pair1146
    1146 pair_query1146.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1146 pair1146
    23865452385123749400000000000 16 4
    (227743969439625515116029465312 + (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1146 pair1146
      19 63 19 63 227743969439625515116029465312
      13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552
      pair_query1146.permutations pair_query1146.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1146 pair1146
        1146 1146 210 4 1 1 3
        1 1 227743969439625515116029465312 227743969439625515116029465312
        _ _ IntegerQuarticData.holo4 pair_query1146 pair_query1146
        holo_map210 holo_dim4 holo_nums4
        entry_holo4_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 19 63 63
        0 0 19 63 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query1292 ordered_query4284
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1336 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 63 19 63
        210 4 1 1 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query1336 ordered_query1336
        mixed_map210 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 19 63 19
        210 4 4 4 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query4240 ordered_query4240
        mixed_map210 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 63 19 19
        0 0 63 19 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query4284 ordered_query1292
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4240 (by decide +kernel))
  · exact scalar036_04

theorem coefficient_1146_1281 :
    rowColumnCheck integerGrams directData pair1146 1281 = true := by
  apply row_decoded_column integerGrams directData pair1146 pair1281
    1281 pair_query1281.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1146 pair1281
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1146 pair1281
      19 63 22 60 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1146.permutations pair_query1281.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1146 pair1281
        1146 1281 210 4 1 2 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1146 pair_query1281
        holo_map210 holo_dim4 holo_nums4
        entry_holo4_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 22 60 63
        192 2 2 7 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1295 ordered_query4083
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 60 22 63
        18 2 4 7 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1333 ordered_query1537
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 22 60 19
        18 2 16 13 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query4243 ordered_query4039
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0461 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 60 22 19
        192 2 16 11 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query4281 ordered_query1493
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0459 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_1147_0060 :
    rowColumnCheck integerGrams directData pair1147 60 = true := by
  apply row_decoded_column integerGrams directData pair1147 pair0060
    60 pair_query0060.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1147 pair0060
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1147 pair0060
      19 64 0 60 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query1147.permutations pair_query0060.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1147 pair0060
        1147 60 144 2 5 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query1147 pair_query0060
        holo_map144 holo_dim2 holo_nums2
        entry_holo2_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 0 60 64
        130 2 17 7 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query1273 ordered_query4084
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0483 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 60 0 64
        18 2 4 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query1333 ordered_query0064
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 0 60 19
        18 2 17 13 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query4288 ordered_query4039
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0489 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 60 0 19
        130 2 16 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query4348 ordered_query0019
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0448 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_1147_0125 :
    rowColumnCheck integerGrams directData pair1147 125 = true := by
  apply row_decoded_column integerGrams directData pair1147 pair0125
    125 pair_query0125.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1147 pair0125
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1147 pair0125
      19 64 1 59 0
      0 0 0 0
      pair_query1147.permutations pair_query0125.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1147 pair0125
        1147 125 144 2 5 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1147 pair_query0125
        holo_map144 holo_dim2 holo_nums2
        entry_holo2_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 1 59 64
        138 2 19 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1274 ordered_query4017
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0539 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 59 1 64
        26 3 4 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1332 ordered_query0131
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 1 59 19
        26 3 11 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4289 ordered_query3972
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0207 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 59 1 19
        138 2 16 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4347 ordered_query0086
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0456 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1147_0189 :
    rowColumnCheck integerGrams directData pair1147 189 = true := by
  apply row_decoded_column integerGrams directData pair1147 pair0189
    189 pair_query0189.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1147 pair0189
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1147 pair0189
      19 64 2 58 0
      0 0 0 0
      pair_query1147.permutations pair_query0189.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1147 pair0189
        1147 189 144 2 5 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1147 pair_query0189
        holo_map144 holo_dim2 holo_nums2
        entry_holo2_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 2 58 64
        10 2 19 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1275 ordered_query3950
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0539 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 58 2 64
        154 3 4 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1331 ordered_query0198
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 2 58 19
        154 3 11 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4290 ordered_query3905
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0207 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 58 2 19
        10 2 16 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4346 ordered_query0153
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0456 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1147_0252 :
    rowColumnCheck integerGrams directData pair1147 252 = true := by
  apply row_decoded_column integerGrams directData pair1147 pair0252
    252 pair_query0252.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1147 pair0252
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1147 pair0252
      19 64 3 57 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query1147.permutations pair_query0252.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1147 pair0252
        1147 252 144 2 5 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query1147 pair_query0252
        holo_map144 holo_dim2 holo_nums2
        entry_holo2_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 3 57 64
        2 1 13 9 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1276 ordered_query3883
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0529 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 57 3 64
        146 3 2 0 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1330 ordered_query0265
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 3 57 19
        146 3 11 7 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query4291 ordered_query3838
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0205 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 57 3 19
        2 1 19 3 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query4345 ordered_query0220
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0763 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_1147_0502 :
    rowColumnCheck integerGrams directData pair1147 502 = true := by
  apply row_decoded_column integerGrams directData pair1147 pair0502
    502 pair_query0502.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1147 pair0502
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1147 pair0502
      19 64 7 61 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1147.permutations pair_query0502.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1147 pair0502
        1147 502 144 2 5 2 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1147 pair_query0502
        holo_map144 holo_dim2 holo_nums2
        entry_holo2_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 7 61 64
        6 2 13 7 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1280 ordered_query4151
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0371 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 61 7 64
        150 4 1 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1334 ordered_query0533
        mixed_map150 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 7 61 19
        150 4 5 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query4295 ordered_query4106
        mixed_map150 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 61 7 19
        6 2 16 4 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query4349 ordered_query0488
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0452 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1147_0733 :
    rowColumnCheck integerGrams directData pair1147 733 = true := by
  apply row_decoded_column integerGrams directData pair1147 pair0733
    733 pair_query0733.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1147 pair0733
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1147 pair0733
      19 64 11 62 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1147.permutations pair_query0733.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1147 pair0733
        1147 733 144 2 5 3 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1147 pair_query0733
        holo_map144 holo_dim2 holo_nums2
        entry_holo2_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 11 62 64
        70 2 13 7 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1284 ordered_query4218
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0371 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 62 11 64
        214 4 1 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1335 ordered_query0801
        mixed_map214 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 11 62 19
        214 4 5 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query4299 ordered_query4173
        mixed_map214 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 62 11 19
        70 2 16 4 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query4350 ordered_query0756
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0452 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1147_0948 :
    rowColumnCheck integerGrams directData pair1147 948 = true := by
  apply row_decoded_column integerGrams directData pair1147 pair0948
    948 pair_query0948.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1147 pair0948
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1147 pair0948
      19 64 15 63 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1147.permutations pair_query0948.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1147 pair0948
        1147 948 144 2 5 4 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1147 pair_query0948
        holo_map144 holo_dim2 holo_nums2
        entry_holo2_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 15 63 64
        66 2 13 7 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1288 ordered_query4285
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0371 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 63 15 64
        210 4 1 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1336 ordered_query1069
        mixed_map210 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 15 63 19
        210 4 5 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query4303 ordered_query4240
        mixed_map210 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 63 15 19
        66 2 16 4 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query4351 ordered_query1024
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0452 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1147_1147 :
    rowColumnCheck integerGrams directData pair1147 1147 = true := by
  apply row_decoded_column integerGrams directData pair1147 pair1147
    1147 pair_query1147.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1147 pair1147
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1147 pair1147
      19 64 19 64 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query1147.permutations pair_query1147.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1147 pair1147
        1147 1147 144 2 5 5 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query1147 pair_query1147
        holo_map144 holo_dim2 holo_nums2
        entry_holo2_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 19 64 64
        0 0 19 64 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query1292 ordered_query4352
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1337 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 64 19 64
        144 2 5 5 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query1337 ordered_query1337
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 19 64 19
        144 2 14 14 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query4307 ordered_query4307
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0406 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 64 19 19
        0 0 64 19 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query4352 ordered_query1292
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4307 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_1147_1456 :
    rowColumnCheck integerGrams directData pair1147 1456 = true := by
  apply row_decoded_column integerGrams directData pair1147 pair1456
    1456 pair_query1456.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1147 pair1456
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1147 pair1456
      19 64 26 65 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1147.permutations pair_query1456.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1147 pair1456
        1147 1456 144 2 5 6 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1147 pair_query1456
        holo_map144 holo_dim2 holo_nums2
        entry_holo2_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 26 65 64
        32 1 33 29 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1299 ordered_query4419
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1349 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 65 26 64
        176 3 6 5 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1338 ordered_query1806
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 26 65 19
        176 3 13 12 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query4314 ordered_query4374
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 65 26 19
        32 1 39 23 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query4353 ordered_query1761
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1583 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1147_1716 :
    rowColumnCheck integerGrams directData pair1147 1716 = true := by
  apply row_decoded_column integerGrams directData pair1147 pair1716
    1716 pair_query1716.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1147 pair1716
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1147 pair1716
      19 64 33 66 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1147.permutations pair_query1716.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1147 pair1716
        1147 1716 144 2 5 7 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1147 pair_query1716
        holo_map144 holo_dim2 holo_nums2
        entry_holo2_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 33 66 64
        34 1 23 39 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1306 ordered_query4486
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0959 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 66 33 64
        178 3 5 6 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1339 ordered_query2275
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0096 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 33 66 19
        178 3 12 13 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query4321 ordered_query4441
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 66 33 19
        34 1 29 33 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query4354 ordered_query2230
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1193 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1147_1826 :
    rowColumnCheck integerGrams directData pair1147 1826 = true := by
  apply row_decoded_column integerGrams directData pair1147 pair1826
    1826 pair_query1826.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1147 pair1826
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1147 pair1826
      19 64 37 50 0
      0 0 0 0
      pair_query1147.permutations pair_query1826.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1147 pair1826
        1147 1826 144 2 5 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1147 pair_query1826
        holo_map144 holo_dim2 holo_nums2
        entry_holo2_0081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 37 50 64
        131 3 2 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1310 ordered_query3414
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 50 37 64
        19 2 4 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1323 ordered_query2543
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 37 50 19
        19 2 25 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4325 ordered_query3369
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0713 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 50 37 19
        131 3 17 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4338 ordered_query2498
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0313 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1147_1854 :
    rowColumnCheck integerGrams directData pair1147 1854 = true := by
  apply row_decoded_column integerGrams directData pair1147 pair1854
    1854 pair_query1854.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1147 pair1854
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1147 pair1854
      19 64 38 49 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1147.permutations pair_query1854.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1147 pair1854
        1147 1854 144 2 5 12 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1147 pair_query1854
        holo_map144 holo_dim2 holo_nums2
        entry_holo2_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 38 49 64
        139 3 4 14 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1311 ordered_query3347
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 49 38 64
        27 3 4 14 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1322 ordered_query2610
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 38 49 19
        27 3 17 9 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4326 ordered_query3302
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0315 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 49 38 19
        139 3 17 9 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4337 ordered_query2565
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0315 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1147_1881 :
    rowColumnCheck integerGrams directData pair1147 1881 = true := by
  apply row_decoded_column integerGrams directData pair1147 pair1881
    1881 pair_query1881.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1147 pair1881
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1147 pair1881
      19 64 39 48 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1147.permutations pair_query1881.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1147 pair1881
        1147 1881 144 2 5 13 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1147 pair_query1881
        holo_map144 holo_dim2 holo_nums2
        entry_holo2_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 39 48 64
        11 3 4 14 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1312 ordered_query3280
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 48 39 64
        155 3 4 14 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1321 ordered_query2677
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 39 48 19
        155 3 17 9 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4327 ordered_query3235
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0315 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 48 39 19
        11 3 17 9 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4336 ordered_query2632
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0315 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1147_1907 :
    rowColumnCheck integerGrams directData pair1147 1907 = true := by
  apply row_decoded_column integerGrams directData pair1147 pair1907
    1907 pair_query1907.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1147 pair1907
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1147 pair1907
      19 64 40 47 0
      0 0 0 0
      pair_query1147.permutations pair_query1907.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1147 pair1907
        1147 1907 144 2 5 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1147 pair_query1907
        holo_map144 holo_dim2 holo_nums2
        entry_holo2_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 40 47 64
        3 2 4 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1313 ordered_query3213
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 47 40 64
        147 3 2 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1320 ordered_query2744
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 40 47 19
        147 3 17 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4328 ordered_query3168
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0313 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 47 40 19
        3 2 25 13 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4335 ordered_query2699
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0713 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1148_0261 :
    rowColumnCheck integerGrams directData pair1148 261 = true := by
  apply row_decoded_column integerGrams directData pair1148 pair0261
    261 pair_query0261.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1148 pair0261
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1148 pair0261
      19 65 3 66 0
      0 0 0 0
      pair_query1148.permutations pair_query0261.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1148 pair0261
        1148 261 176 3 6 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1148 pair_query0261
        holo_map176 holo_dim3 holo_nums3
        entry_holo3_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 3 66 65
        2 1 13 39 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1276 ordered_query4487
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0559 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 66 3 65
        178 3 5 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1339 ordered_query0266
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0090 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 3 66 19
        178 3 11 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4358 ordered_query4441
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0211 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 66 3 19
        2 1 29 3 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4421 ordered_query0220
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1163 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1148_1148 :
    rowColumnCheck integerGrams directData pair1148 1148 = true := by
  apply row_decoded_column integerGrams directData pair1148 pair1148
    1148 pair_query1148.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1148 pair1148
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1148 pair1148
      19 65 19 65 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1148.permutations pair_query1148.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1148 pair1148
        1148 1148 176 3 6 6 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1148 pair_query1148
        holo_map176 holo_dim3 holo_nums3
        entry_holo3_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 19 65 65
        0 0 19 65 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1292 ordered_query4420
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1338 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 65 19 65
        176 3 6 6 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1338 ordered_query1338
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 19 65 19
        176 3 12 12 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4374 ordered_query4374
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 65 19 19
        0 0 65 19 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4420 ordered_query1292
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4374 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1148_1455 :
    rowColumnCheck integerGrams directData pair1148 1455 = true := by
  apply row_decoded_column integerGrams directData pair1148 pair1455
    1455 pair_query1455.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1148 pair1455
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1148 pair1455
      19 65 26 64 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query1148.permutations pair_query1455.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1148 pair1455
        1148 1455 176 3 6 5 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1148 pair_query1455
        holo_map176 holo_dim3 holo_nums3
        entry_holo3_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 26 64 65
        32 1 33 39 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1299 ordered_query4353
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1359 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 64 26 65
        144 2 5 6 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1337 ordered_query1807
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 26 64 19
        144 2 15 14 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4381 ordered_query4307
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0434 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 64 26 19
        32 1 29 23 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4419 ordered_query1761
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1183 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_1148_1605 :
    rowColumnCheck integerGrams directData pair1148 1605 = true := by
  apply row_decoded_column integerGrams directData pair1148 pair1605
    1605 pair_query1605.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1148 pair1605
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1148 pair1605
      19 65 30 60 0
      0 0 0 0
      pair_query1148.permutations pair_query1605.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1148 pair1605
        1148 1605 176 3 6 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1148 pair_query1605
        holo_map176 holo_dim3 holo_nums3
        entry_holo3_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 30 60 65
        162 2 21 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1303 ordered_query4085
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0595 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 60 30 65
        18 2 4 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1333 ordered_query2075
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 30 60 19
        18 2 18 13 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4385 ordered_query4039
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0517 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 60 30 19
        162 2 16 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4415 ordered_query2029
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0472 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1148_1640 :
    rowColumnCheck integerGrams directData pair1148 1640 = true := by
  apply row_decoded_column integerGrams directData pair1148 pair1640
    1640 pair_query1640.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1148 pair1640
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1148 pair1640
      19 65 31 59 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1148.permutations pair_query1640.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1148 pair1640
        1148 1640 176 3 6 4 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1148 pair_query1640
        holo_map176 holo_dim3 holo_nums3
        entry_holo3_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 31 59 65
        170 2 23 7 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1304 ordered_query4018
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0651 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 59 31 65
        26 3 4 6 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1332 ordered_query2142
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 31 59 19
        26 3 12 9 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4386 ordered_query3972
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 59 31 19
        170 2 16 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4414 ordered_query2096
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0474 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1148_1674 :
    rowColumnCheck integerGrams directData pair1148 1674 = true := by
  apply row_decoded_column integerGrams directData pair1148 pair1674
    1674 pair_query1674.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1148 pair1674
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1148 pair1674
      19 65 32 58 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1148.permutations pair_query1674.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1148 pair1674
        1148 1674 176 3 6 3 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1148 pair_query1674
        holo_map176 holo_dim3 holo_nums3
        entry_holo3_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 32 58 65
        42 2 23 7 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1305 ordered_query3951
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0651 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 58 32 65
        154 3 4 6 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1331 ordered_query2209
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 32 58 19
        154 3 12 9 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4387 ordered_query3905
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 58 32 19
        42 2 16 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4413 ordered_query2163
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0474 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1148_1707 :
    rowColumnCheck integerGrams directData pair1148 1707 = true := by
  apply row_decoded_column integerGrams directData pair1148 pair1707
    1707 pair_query1707.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1148 pair1707
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1148 pair1707
      19 65 33 57 0
      0 0 0 0
      pair_query1148.permutations pair_query1707.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1148 pair1707
        1148 1707 176 3 6 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1148 pair_query1707
        holo_map176 holo_dim3 holo_nums3
        entry_holo3_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 33 57 65
        34 1 23 9 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1306 ordered_query3884
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0929 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 57 33 65
        146 3 2 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1330 ordered_query2276
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 33 57 19
        146 3 12 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4388 ordered_query3838
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0223 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 57 33 19
        34 1 19 33 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4412 ordered_query2230
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0793 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1148_1916 :
    rowColumnCheck integerGrams directData pair1148 1916 = true := by
  apply row_decoded_column integerGrams directData pair1148 pair1916
    1916 pair_query1916.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1148 pair1916
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1148 pair1916
      19 65 40 56 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1148.permutations pair_query1916.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1148 pair1916
        1148 1916 176 3 6 8 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1148 pair_query1916
        holo_map176 holo_dim3 holo_nums3
        entry_holo3_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 40 56 65
        3 2 4 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1313 ordered_query3817
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 56 40 65
        179 3 5 14 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1329 ordered_query2745
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 40 56 19
        179 3 17 13 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4395 ordered_query3771
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0319 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 56 40 19
        3 2 26 13 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4411 ordered_query2699
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0741 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1148_2051 :
    rowColumnCheck integerGrams directData pair1148 2051 = true := by
  apply row_decoded_column integerGrams directData pair1148 pair2051
    2051 pair_query2051.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1148 pair2051
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1148 pair2051
      19 65 46 50 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query1148.permutations pair_query2051.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1148 pair2051
        1148 2051 176 3 6 7 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1148 pair_query2051
        holo_map176 holo_dim3 holo_nums3
        entry_holo3_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 46 50 65
        163 3 5 14 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1319 ordered_query3415
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 50 46 65
        19 2 4 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1323 ordered_query3147
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 46 50 19
        19 2 26 13 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4401 ordered_query3369
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0741 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 50 46 19
        163 3 17 13 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4405 ordered_query3101
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0319 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_1149_0260 :
    rowColumnCheck integerGrams directData pair1149 260 = true := by
  apply row_decoded_column integerGrams directData pair1149 pair0260
    260 pair_query0260.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1149 pair0260
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1149 pair0260
      19 66 3 65 0
      0 0 0 0
      pair_query1149.permutations pair_query0260.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1149 pair0260
        1149 260 178 3 5 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1149 pair_query0260
        holo_map178 holo_dim3 holo_nums3
        entry_holo3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 3 65 66
        2 1 13 29 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1276 ordered_query4421
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0549 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 65 3 66
        176 3 6 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1338 ordered_query0267
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0108 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 3 65 19
        176 3 11 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4425 ordered_query4374
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0210 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 65 3 19
        2 1 39 3 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4487 ordered_query0220
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1563 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1149_1149 :
    rowColumnCheck integerGrams directData pair1149 1149 = true := by
  apply row_decoded_column integerGrams directData pair1149 pair1149
    1149 pair_query1149.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1149 pair1149
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1149 pair1149
      19 66 19 66 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1149.permutations pair_query1149.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1149 pair1149
        1149 1149 178 3 5 5 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1149 pair_query1149
        holo_map178 holo_dim3 holo_nums3
        entry_holo3_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 19 66 66
        0 0 19 66 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1292 ordered_query4488
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1339 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 66 19 66
        178 3 5 5 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1339 ordered_query1339
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0095 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 19 66 19
        178 3 13 13 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4441 ordered_query4441
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 66 19 19
        0 0 66 19 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4488 ordered_query1292
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4441 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1149_1325 :
    rowColumnCheck integerGrams directData pair1149 1325 = true := by
  apply row_decoded_column integerGrams directData pair1149 pair1325
    1325 pair_query1325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1149 pair1325
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1149 pair1325
      19 66 23 60 0
      0 0 0 0
      pair_query1149.permutations pair_query1325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1149 pair1325
        1149 1325 178 3 5 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1149 pair_query1325
        holo_map178 holo_dim3 holo_nums3
        entry_holo3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 23 60 66
        160 2 25 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1296 ordered_query4086
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0707 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 60 23 66
        18 2 4 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1333 ordered_query1607
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0120 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 23 60 19
        18 2 19 13 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4445 ordered_query4039
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0545 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 60 23 19
        160 2 16 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4482 ordered_query1560
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0468 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1149_1367 :
    rowColumnCheck integerGrams directData pair1149 1367 = true := by
  apply row_decoded_column integerGrams directData pair1149 pair1367
    1367 pair_query1367.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1149 pair1367
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1149 pair1367
      19 66 24 59 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1149.permutations pair_query1367.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1149 pair1367
        1149 1367 178 3 5 4 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1149 pair_query1367
        holo_map178 holo_dim3 holo_nums3
        entry_holo3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 24 59 66
        168 2 27 7 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1297 ordered_query4019
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0763 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 59 24 66
        26 3 4 5 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1332 ordered_query1674
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 24 59 19
        26 3 13 9 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4446 ordered_query3972
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0243 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 59 24 19
        168 2 16 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4481 ordered_query1627
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0470 (by decide +kernel))
  · exact scalar056_02

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1149_1408 :
    rowColumnCheck integerGrams directData pair1149 1408 = true := by
  apply row_decoded_column integerGrams directData pair1149 pair1408
    1408 pair_query1408.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1149 pair1408
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1149 pair1408
      19 66 25 58 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1149.permutations pair_query1408.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1149 pair1408
        1149 1408 178 3 5 3 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1149 pair_query1408
        holo_map178 holo_dim3 holo_nums3
        entry_holo3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 25 58 66
        40 2 27 7 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1298 ordered_query3952
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0763 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 58 25 66
        154 3 4 5 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1331 ordered_query1741
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 25 58 19
        154 3 13 9 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4447 ordered_query3905
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0243 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 58 25 19
        40 2 16 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4480 ordered_query1694
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0470 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1149_1448 :
    rowColumnCheck integerGrams directData pair1149 1448 = true := by
  apply row_decoded_column integerGrams directData pair1149 pair1448
    1448 pair_query1448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1149 pair1448
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1149 pair1448
      19 66 26 57 0
      0 0 0 0
      pair_query1149.permutations pair_query1448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1149 pair1448
        1149 1448 178 3 5 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1149 pair_query1448
        holo_map178 holo_dim3 holo_nums3
        entry_holo3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 26 57 66
        32 1 33 9 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1299 ordered_query3885
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1329 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 57 26 66
        146 3 2 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1330 ordered_query1808
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 26 57 19
        146 3 13 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4448 ordered_query3838
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0241 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 57 26 19
        32 1 19 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4479 ordered_query1761
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0783 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1149_1714 :
    rowColumnCheck integerGrams directData pair1149 1714 = true := by
  apply row_decoded_column integerGrams directData pair1149 pair1714
    1714 pair_query1714.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1149 pair1714
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1149 pair1714
      19 66 33 64 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query1149.permutations pair_query1714.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1149 pair1714
        1149 1714 178 3 5 6 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1149 pair_query1714
        holo_map178 holo_dim3 holo_nums3
        entry_holo3_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 33 64 66
        34 1 23 29 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1306 ordered_query4354
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0949 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 64 33 66
        144 2 5 7 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1337 ordered_query2277
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 33 64 19
        144 2 16 14 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4455 ordered_query4307
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0462 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 64 33 19
        34 1 39 33 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4486 ordered_query2230
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1593 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_1149_1915 :
    rowColumnCheck integerGrams directData pair1149 1915 = true := by
  apply row_decoded_column integerGrams directData pair1149 pair1915
    1915 pair_query1915.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1149 pair1915
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1149 pair1915
      19 66 40 55 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1149.permutations pair_query1915.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1149 pair1915
        1149 1915 178 3 5 8 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1149 pair_query1915
        holo_map178 holo_dim3 holo_nums3
        entry_holo3_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 40 55 66
        3 2 4 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1313 ordered_query3751
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 55 40 66
        177 3 6 14 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1328 ordered_query2746
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0122 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 40 55 19
        177 3 17 12 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4462 ordered_query3704
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 55 40 19
        3 2 27 13 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4477 ordered_query2699
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0769 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1149_2030 :
    rowColumnCheck integerGrams directData pair1149 2030 = true := by
  apply row_decoded_column integerGrams directData pair1149 pair2030
    2030 pair_query2030.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1149 pair2030
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1149 pair2030
      19 66 45 50 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query1149.permutations pair_query2030.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1149 pair2030
        1149 2030 178 3 5 7 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1149 pair_query2030
        holo_map178 holo_dim3 holo_nums3
        entry_holo3_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 45 50 66
        161 3 6 14 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1318 ordered_query3416
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0122 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 50 45 66
        19 2 4 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1323 ordered_query3081
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 45 50 19
        19 2 27 13 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4467 ordered_query3369
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0769 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 50 45 19
        161 3 17 12 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4472 ordered_query3034
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0318 (by decide +kernel))
  · exact scalar056_05

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
