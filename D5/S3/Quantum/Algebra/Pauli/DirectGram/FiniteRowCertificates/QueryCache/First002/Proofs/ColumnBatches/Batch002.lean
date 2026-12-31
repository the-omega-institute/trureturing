/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First002/Proofs/ColumnBatches/Batch002
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First002/Proofs/ColumnBatches/Batch002.coefficient_0179_0179
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Entries002Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Entries002Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Ordered002Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Entries003Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Ordered003Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Ordered004Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Ordered005Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Entries006Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Ordered006Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Entries007Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Entries007Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Ordered007Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.MapsAndSupport040
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part03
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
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

theorem coefficient_0179_0179 :
    rowColumnCheck integerGrams directData pair0179 179 = true := by
  apply row_decoded_column integerGrams directData pair0179 pair0179
    179 pair_query0179.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0179 pair0179
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0179 pair0179
      2 48 2 48 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0179.permutations pair_query0179.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0179 pair0179
        179 179 145 2 8 8 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0179 pair_query0179
        holo_map145 holo_dim2 holo_nums2
        entry_holo2_0120 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 2 48 48
        0 0 2 48 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0136 ordered_query3264
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0182 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 48 2 48
        145 2 8 8 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0182 ordered_query0182
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 2 48 2
        145 2 19 19 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query3218 ordered_query3218
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0551 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 48 2 2
        0 0 48 2 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query3264 ordered_query0136
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3218 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_0179_0242 :
    rowColumnCheck integerGrams directData pair0179 242 = true := by
  apply row_decoded_column integerGrams directData pair0179 pair0242
    242 pair_query0242.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0179 pair0242
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0179 pair0242
      2 48 3 47 0
      0 0 0 0
      pair_query0179.permutations pair_query0242.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0179 pair0242
        179 242 145 2 8 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0179 pair_query0242
        holo_map145 holo_dim2 holo_nums2
        entry_holo2_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 3 47 48
        8 1 20 8 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0137 ordered_query3197
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0808 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 47 3 48
        153 2 1 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0181 ordered_query0249
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 3 47 2
        153 2 18 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3219 ordered_query3151
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0514 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 47 3 2
        8 1 18 30 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3263 ordered_query0203
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0750 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0179_0492 :
    rowColumnCheck integerGrams directData pair0179 492 = true := by
  apply row_decoded_column integerGrams directData pair0179 pair0492
    492 pair_query0492.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0179 pair0492
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0179 pair0492
      2 48 7 51 0
      0 0 0 0
      pair_query0179.permutations pair_query0492.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0179 pair0492
        179 492 145 2 8 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0179 pair_query0492
        holo_map145 holo_dim2 holo_nums2
        entry_holo2_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 7 51 48
        12 2 8 15 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0141 ordered_query3465
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 51 7 48
        157 3 0 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0185 ordered_query0517
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 7 51 2
        157 3 9 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3223 ordered_query3419
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 51 7 2
        12 2 6 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3267 ordered_query0471
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0187 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0179_0723 :
    rowColumnCheck integerGrams directData pair0179 723 = true := by
  apply row_decoded_column integerGrams directData pair0179 pair0723
    723 pair_query0723.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0179 pair0723
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0179 pair0723
      2 48 11 52 0
      0 0 0 0
      pair_query0179.permutations pair_query0723.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0179 pair0723
        179 723 145 2 8 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0179 pair_query0723
        holo_map145 holo_dim2 holo_nums2
        entry_holo2_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 11 52 48
        76 2 8 15 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0145 ordered_query3532
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 52 11 48
        221 3 0 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0186 ordered_query0785
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 11 52 2
        221 3 9 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3227 ordered_query3486
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 52 11 2
        76 2 6 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3268 ordered_query0739
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0187 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0179_0938 :
    rowColumnCheck integerGrams directData pair0179 938 = true := by
  apply row_decoded_column integerGrams directData pair0179 pair0938
    938 pair_query0938.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0179 pair0938
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0179 pair0938
      2 48 15 53 0
      0 0 0 0
      pair_query0179.permutations pair_query0938.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0179 pair0938
        179 938 145 2 8 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0179 pair_query0938
        holo_map145 holo_dim2 holo_nums2
        entry_holo2_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 15 53 48
        72 2 8 15 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0149 ordered_query3599
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 53 15 48
        217 3 0 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0187 ordered_query1053
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 15 53 2
        217 3 9 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3231 ordered_query3553
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 53 15 2
        72 2 6 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3269 ordered_query1007
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0187 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0179_1137 :
    rowColumnCheck integerGrams directData pair0179 1137 = true := by
  apply row_decoded_column integerGrams directData pair0179 pair1137
    1137 pair_query1137.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0179 pair1137
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0179 pair1137
      2 48 19 54 0
      0 0 0 0
      pair_query0179.permutations pair_query1137.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0179 pair1137
        179 1137 145 2 8 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0179 pair_query1137
        holo_map145 holo_dim2 holo_nums2
        entry_holo2_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 19 54 48
        10 2 8 15 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0153 ordered_query3666
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 54 19 48
        155 3 0 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0188 ordered_query1321
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 19 54 2
        155 3 9 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3235 ordered_query3620
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 54 19 2
        10 2 6 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3270 ordered_query1275
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0187 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0179_1446 :
    rowColumnCheck integerGrams directData pair0179 1446 = true := by
  apply row_decoded_column integerGrams directData pair0179 pair1446
    1446 pair_query1446.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0179 pair1446
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0179 pair1446
      2 48 26 55 0
      0 0 0 0
      pair_query0179.permutations pair_query1446.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0179 pair1446
        179 1446 145 2 8 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0179 pair_query1446
        holo_map145 holo_dim2 holo_nums2
        entry_holo2_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 26 55 48
        42 2 8 15 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0160 ordered_query3733
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 55 26 48
        187 3 0 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0189 ordered_query1790
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 26 55 2
        187 3 9 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3242 ordered_query3687
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 55 26 2
        42 2 6 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3271 ordered_query1744
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0187 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0179_1706 :
    rowColumnCheck integerGrams directData pair0179 1706 = true := by
  apply row_decoded_column integerGrams directData pair0179 pair1706
    1706 pair_query1706.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0179 pair1706
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0179 pair1706
      2 48 33 56 0
      0 0 0 0
      pair_query0179.permutations pair_query1706.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0179 pair1706
        179 1706 145 2 8 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0179 pair_query1706
        holo_map145 holo_dim2 holo_nums2
        entry_holo2_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 33 56 48
        40 2 8 15 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0167 ordered_query3800
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 56 33 48
        185 3 0 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0190 ordered_query2259
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 33 56 2
        185 3 9 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3249 ordered_query3754
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 56 33 2
        40 2 6 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3272 ordered_query2213
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0187 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0179_1836 :
    rowColumnCheck integerGrams directData pair0179 1836 = true := by
  apply row_decoded_column integerGrams directData pair0179 pair1836
    1836 pair_query1836.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0179 pair1836
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0179 pair1836
      2 48 37 60 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query0179.permutations pair_query1836.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0179 pair1836
        179 1836 145 2 8 10 14
        (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0179 pair_query1836
        holo_map145 holo_dim2 holo_nums2
        entry_holo2_0122 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 37 60 48
        137 2 1 27 28
        1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0171 ordered_query4068
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 60 37 48
        24 2 8 24 28
        1 (-1) (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query0194 ordered_query2527
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 37 60 2
        24 2 21 19 28
        (-1) 1 (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query3253 ordered_query4022
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0607 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 60 37 2
        137 2 22 10 28
        (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query3276 ordered_query2481
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0626 (by decide +kernel))
  · exact scalar047_01

theorem coefficient_0179_1864 :
    rowColumnCheck integerGrams directData pair0179 1864 = true := by
  apply row_decoded_column integerGrams directData pair0179 pair1864
    1864 pair_query1864.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0179 pair1864
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0179 pair1864
      2 48 38 59 0
      0 0 0 0
      pair_query0179.permutations pair_query1864.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0179 pair1864
        179 1864 145 2 8 13 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0179 pair_query1864
        holo_map145 holo_dim2 holo_nums2
        entry_holo2_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 38 59 48
        129 2 8 26 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0172 ordered_query4001
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 59 38 48
        16 1 2 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0193 ordered_query2594
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0111 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 38 59 2
        16 1 21 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3254 ordered_query3955
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0852 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 59 38 2
        129 2 23 19 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3275 ordered_query2548
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0663 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0179_1891 :
    rowColumnCheck integerGrams directData pair0179 1891 = true := by
  apply row_decoded_column integerGrams directData pair0179 pair1891
    1891 pair_query1891.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0179 pair1891
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0179 pair1891
      2 48 39 58 0
      0 0 0 0
      pair_query0179.permutations pair_query1891.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0179 pair1891
        179 1891 145 2 8 12 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0179 pair_query1891
        holo_map145 holo_dim2 holo_nums2
        entry_holo2_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 39 58 48
        1 1 2 31 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0173 ordered_query3934
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0111 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 58 39 48
        144 2 8 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0192 ordered_query2661
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 39 58 2
        144 2 23 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3255 ordered_query3888
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0663 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 58 39 2
        1 1 21 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3274 ordered_query2615
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0852 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0179_1917 :
    rowColumnCheck integerGrams directData pair0179 1917 = true := by
  apply row_decoded_column integerGrams directData pair0179 pair1917
    1917 pair_query1917.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0179 pair1917
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0179 pair1917
      2 48 40 57 181455657647865285794310501300
      (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675)
      pair_query0179.permutations pair_query1917.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0179 pair1917
        179 1917 145 2 8 11 14
        (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0179 pair_query1917
        holo_map145 holo_dim2 holo_nums2
        entry_holo2_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 40 57 48
        9 2 8 24 28
        1 1 (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query0174 ordered_query3867
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 57 40 48
        152 2 1 27 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0191 ordered_query2728
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 40 57 2
        152 2 22 10 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query3256 ordered_query3821
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0626 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 57 40 2
        9 2 21 19 28
        1 1 (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query3273 ordered_query2682
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0607 (by decide +kernel))
  · exact scalar030_00

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0180_0047 :
    rowColumnCheck integerGrams directData pair0180 47 = true := by
  apply row_decoded_column integerGrams directData pair0180 pair0047
    47 pair_query0047.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0180 pair0047
    23865452385123749400000000000 0 4
    ((-4375064988034342296894599400) + ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0180 pair0047
      2 49 0 47 (-4375064988034342296894599400)
      (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670)
      pair_query0180.permutations pair_query0047.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0180 pair0047
        180 47 17 1 2 0 20
        1 1 (-4375064988034342296894599400) (-4375064988034342296894599400)
        _ _ IntegerQuarticData.holo1 pair_query0180 pair_query0047
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 0 47 49
        136 1 10 8 40
        1 1 (-35964312992178502628690843850) (-35964312992178502628690843850) IntegerQuarticData.mixed1
        ordered_query0134 ordered_query3198
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0408 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 47 0 49
        153 2 1 0 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query0181 ordered_query0049
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 0 47 2
        153 2 17 10 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query3283 ordered_query3151
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0486 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 47 0 2
        136 1 18 0 40
        1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1
        ordered_query3330 ordered_query0002
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0720 (by decide +kernel))
  · exact scalar057_05

theorem coefficient_0180_0114 :
    rowColumnCheck integerGrams directData pair0180 114 = true := by
  apply row_decoded_column integerGrams directData pair0180 pair0114
    114 pair_query0114.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0180 pair0114
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0180 pair0114
      2 49 1 48 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0180.permutations pair_query0114.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0180 pair0114
        180 114 17 1 2 1 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0180 pair_query0114
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 1 48 49
        128 1 20 38 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0135 ordered_query3265
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0838 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 48 1 49
        145 2 8 9 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query0182 ordered_query0116
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 1 48 2
        145 2 18 19 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query3284 ordered_query3218
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0523 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 48 1 2
        128 1 28 30 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query3331 ordered_query0069
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1150 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0180_0180 :
    rowColumnCheck integerGrams directData pair0180 180 = true := by
  apply row_decoded_column integerGrams directData pair0180 pair0180
    180 pair_query0180.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0180 pair0180
    23865452385123749400000000000 16 4
    (216693743492077617554804555540 + ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0180 pair0180
      2 49 2 49 216693743492077617554804555540
      (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520)
      pair_query0180.permutations pair_query0180.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0180 pair0180
        180 180 17 1 2 2 20
        1 1 216693743492077617554804555540 216693743492077617554804555540
        _ _ IntegerQuarticData.holo1 pair_query0180 pair_query0180
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 2 49 49
        0 0 2 49 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query0136 ordered_query3332
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0183 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 49 2 49
        17 1 2 2 40
        1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1
        ordered_query0183 ordered_query0183
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 2 49 2
        17 1 12 12 40
        1 1 61196694236783576917137692000 61196694236783576917137692000 IntegerQuarticData.mixed1
        ordered_query3285 ordered_query3285
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0492 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 49 2 2
        0 0 49 2 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query3332 ordered_query0136
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3285 (by decide +kernel))
  · exact scalar057_06

theorem coefficient_0180_0245 :
    rowColumnCheck integerGrams directData pair0180 245 = true := by
  apply row_decoded_column integerGrams directData pair0180 pair0245
    245 pair_query0245.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0180 pair0245
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0180 pair0245
      2 49 3 50 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0180.permutations pair_query0245.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0180 pair0245
        180 245 17 1 2 3 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0180 pair_query0245
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 3 50 49
        8 1 20 38 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0137 ordered_query3399
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0838 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 50 3 49
        25 2 8 9 28
        1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query0184 ordered_query0250
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 3 50 2
        25 2 18 19 28
        1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query3286 ordered_query3352
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0523 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 50 3 2
        8 1 28 30 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query3333 ordered_query0203
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1150 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0180_0309 :
    rowColumnCheck integerGrams directData pair0180 309 = true := by
  apply row_decoded_column integerGrams directData pair0180 pair0309
    309 pair_query0309.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0180 pair0309
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0180 pair0309
      2 49 4 51 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0180.permutations pair_query0309.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0180 pair0309
        180 309 17 1 2 4 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0180 pair_query0309
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 4 51 49
        140 2 1 15 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0138 ordered_query3466
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 51 4 49
        157 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0185 ordered_query0317
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 4 51 2
        157 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3287 ordered_query3419
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 51 4 2
        140 2 6 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3334 ordered_query0270
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0178 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0180_0552 :
    rowColumnCheck integerGrams directData pair0180 552 = true := by
  apply row_decoded_column integerGrams directData pair0180 pair0552
    552 pair_query0552.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0180 pair0552
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0180 pair0552
      2 49 8 52 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0180.permutations pair_query0552.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0180 pair0552
        180 552 17 1 2 5 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0180 pair_query0552
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 8 52 49
        204 2 1 15 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0142 ordered_query3533
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 52 8 49
        221 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0186 ordered_query0585
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 8 52 2
        221 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3291 ordered_query3486
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 52 8 2
        204 2 6 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3335 ordered_query0538
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0178 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0180_0779 :
    rowColumnCheck integerGrams directData pair0180 779 = true := by
  apply row_decoded_column integerGrams directData pair0180 pair0779
    779 pair_query0779.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0180 pair0779
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0180 pair0779
      2 49 12 53 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0180.permutations pair_query0779.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0180 pair0779
        180 779 17 1 2 6 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0180 pair_query0779
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 12 53 49
        200 2 1 15 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0146 ordered_query3600
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 53 12 49
        217 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0187 ordered_query0853
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 12 53 2
        217 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3295 ordered_query3553
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 53 12 2
        200 2 6 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3336 ordered_query0806
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0178 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0180_0990 :
    rowColumnCheck integerGrams directData pair0180 990 = true := by
  apply row_decoded_column integerGrams directData pair0180 pair0990
    990 pair_query0990.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0180 pair0990
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0180 pair0990
      2 49 16 54 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0180.permutations pair_query0990.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0180 pair0990
        180 990 17 1 2 7 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0180 pair_query0990
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 16 54 49
        138 2 1 15 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0150 ordered_query3667
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 54 16 49
        155 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0188 ordered_query1121
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 16 54 2
        155 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3299 ordered_query3620
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 54 16 2
        138 2 6 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3337 ordered_query1074
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0178 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0180_1320 :
    rowColumnCheck integerGrams directData pair0180 1320 = true := by
  apply row_decoded_column integerGrams directData pair0180 pair1320
    1320 pair_query1320.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0180 pair1320
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0180 pair1320
      2 49 23 55 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0180.permutations pair_query1320.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0180 pair1320
        180 1320 17 1 2 8 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0180 pair_query1320
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 23 55 49
        170 2 1 15 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0157 ordered_query3734
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 55 23 49
        187 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0189 ordered_query1590
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 23 55 2
        187 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3306 ordered_query3687
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 55 23 2
        170 2 6 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3338 ordered_query1543
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0178 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0180_1601 :
    rowColumnCheck integerGrams directData pair0180 1601 = true := by
  apply row_decoded_column integerGrams directData pair0180 pair1601
    1601 pair_query1601.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0180 pair1601
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0180 pair1601
      2 49 30 56 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0180.permutations pair_query1601.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0180 pair1601
        180 1601 17 1 2 9 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0180 pair_query1601
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 30 56 49
        168 2 1 15 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0164 ordered_query3801
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 56 30 49
        185 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0190 ordered_query2059
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 30 56 2
        185 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3313 ordered_query3754
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 56 30 2
        168 2 6 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3339 ordered_query2012
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0178 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0180_1833 :
    rowColumnCheck integerGrams directData pair0180 1833 = true := by
  apply row_decoded_column integerGrams directData pair0180 pair1833
    1833 pair_query1833.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0180 pair1833
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0180 pair1833
      2 49 37 57 0
      0 0 0 0
      pair_query0180.permutations pair_query1833.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0180 pair1833
        180 1833 17 1 2 10 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0180 pair_query1833
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 37 57 49
        137 2 1 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0171 ordered_query3868
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 57 37 49
        152 2 1 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0191 ordered_query2528
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 37 57 2
        152 2 21 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3320 ordered_query3821
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0598 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 57 37 2
        137 2 21 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3340 ordered_query2481
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0598 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0180_1863 :
    rowColumnCheck integerGrams directData pair0180 1863 = true := by
  apply row_decoded_column integerGrams directData pair0180 pair1863
    1863 pair_query1863.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0180 pair1863
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0180 pair1863
      2 49 38 58 0
      0 0 0 0
      pair_query0180.permutations pair_query1863.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0180 pair1863
        180 1863 17 1 2 11 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0180 pair_query1863
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 38 58 49
        129 2 8 27 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0172 ordered_query3935
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 58 38 49
        144 2 8 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0192 ordered_query2595
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 38 58 2
        144 2 22 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3321 ordered_query3888
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0635 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 58 38 2
        129 2 22 19 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3341 ordered_query2548
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0635 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0180_1892 :
    rowColumnCheck integerGrams directData pair0180 1892 = true := by
  apply row_decoded_column integerGrams directData pair0180 pair1892
    1892 pair_query1892.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0180 pair1892
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0180 pair1892
      2 49 39 59 0
      0 0 0 0
      pair_query0180.permutations pair_query1892.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0180 pair1892
        180 1892 17 1 2 12 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0180 pair_query1892
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 39 59 49
        1 1 2 32 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0173 ordered_query4002
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 59 39 49
        16 1 2 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0193 ordered_query2662
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 39 59 2
        16 1 22 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3322 ordered_query3955
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0892 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 59 39 2
        1 1 22 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3342 ordered_query2615
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0892 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0180_1920 :
    rowColumnCheck integerGrams directData pair0180 1920 = true := by
  apply row_decoded_column integerGrams directData pair0180 pair1920
    1920 pair_query1920.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0180 pair1920
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0180 pair1920
      2 49 40 60 0
      0 0 0 0
      pair_query0180.permutations pair_query1920.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0180 pair1920
        180 1920 17 1 2 13 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0180 pair_query1920
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 40 60 49
        9 2 8 27 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0174 ordered_query4069
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 60 40 49
        24 2 8 27 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0194 ordered_query2729
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 40 60 2
        24 2 22 19 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3323 ordered_query4022
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0635 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 60 40 2
        9 2 22 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3343 ordered_query2682
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0635 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0180_1947 :
    rowColumnCheck integerGrams directData pair0180 1947 = true := by
  apply row_decoded_column integerGrams directData pair0180 pair1947
    1947 pair_query1947.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0180 pair1947
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0180 pair1947
      2 49 41 61 0
      0 0 0 0
      pair_query0180.permutations pair_query1947.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0180 pair1947
        180 1947 17 1 2 14 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0180 pair_query1947
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 41 61 49
        141 3 0 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0175 ordered_query4136
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 61 41 49
        156 3 0 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0195 ordered_query2796
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 41 61 2
        156 3 14 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3324 ordered_query4089
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 61 41 2
        141 3 14 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3344 ordered_query2749
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0180_1973 :
    rowColumnCheck integerGrams directData pair0180 1973 = true := by
  apply row_decoded_column integerGrams directData pair0180 pair1973
    1973 pair_query1973.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0180 pair1973
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0180 pair1973
      2 49 42 62 0
      0 0 0 0
      pair_query0180.permutations pair_query1973.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0180 pair1973
        180 1973 17 1 2 15 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0180 pair_query1973
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 42 62 49
        205 3 0 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0176 ordered_query4203
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 62 42 49
        220 3 0 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0196 ordered_query2863
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 42 62 2
        220 3 14 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3325 ordered_query4156
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 62 42 2
        205 3 14 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3345 ordered_query2816
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0180_1998 :
    rowColumnCheck integerGrams directData pair0180 1998 = true := by
  apply row_decoded_column integerGrams directData pair0180 pair1998
    1998 pair_query1998.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0180 pair1998
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0180 pair1998
      2 49 43 63 0
      0 0 0 0
      pair_query0180.permutations pair_query1998.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0180 pair1998
        180 1998 17 1 2 16 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0180 pair_query1998
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 43 63 49
        201 3 0 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0177 ordered_query4270
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 63 43 49
        216 3 0 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0197 ordered_query2930
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 43 63 2
        216 3 14 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3326 ordered_query4223
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 63 43 2
        201 3 14 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3346 ordered_query2883
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0180_2022 :
    rowColumnCheck integerGrams directData pair0180 2022 = true := by
  apply row_decoded_column integerGrams directData pair0180 pair2022
    2022 pair_query2022.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0180 pair2022
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0180 pair2022
      2 49 44 64 0
      0 0 0 0
      pair_query0180.permutations pair_query2022.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0180 pair2022
        180 2022 17 1 2 17 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0180 pair_query2022
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 44 64 49
        139 3 0 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0178 ordered_query4337
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 64 44 49
        154 3 0 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0198 ordered_query2997
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 44 64 2
        154 3 14 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3327 ordered_query4290
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 64 44 2
        139 3 14 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3347 ordered_query2950
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0180_2045 :
    rowColumnCheck integerGrams directData pair0180 2045 = true := by
  apply row_decoded_column integerGrams directData pair0180 pair2045
    2045 pair_query2045.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0180 pair2045
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0180 pair2045
      2 49 45 65 0
      0 0 0 0
      pair_query0180.permutations pair_query2045.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0180 pair2045
        180 2045 17 1 2 18 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0180 pair_query2045
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 45 65 49
        171 3 0 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0179 ordered_query4404
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 65 45 49
        186 3 0 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0199 ordered_query3064
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 45 65 2
        186 3 14 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3328 ordered_query4357
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 65 45 2
        171 3 14 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3348 ordered_query3017
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0180_2067 :
    rowColumnCheck integerGrams directData pair0180 2067 = true := by
  apply row_decoded_column integerGrams directData pair0180 pair2067
    2067 pair_query2067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0180 pair2067
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0180 pair2067
      2 49 46 66 0
      0 0 0 0
      pair_query0180.permutations pair_query2067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0180 pair2067
        180 2067 17 1 2 19 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0180 pair_query2067
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 46 66 49
        169 3 0 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0180 ordered_query4471
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 66 46 49
        184 3 0 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0200 ordered_query3131
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 46 66 2
        184 3 14 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3329 ordered_query4424
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 66 46 2
        169 3 14 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3349 ordered_query3084
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0181_0048 :
    rowColumnCheck integerGrams directData pair0181 48 = true := by
  apply row_decoded_column integerGrams directData pair0181 pair0048
    48 pair_query0048.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0181 pair0048
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0181 pair0048
      2 50 0 48 0
      0 0 0 0
      pair_query0181.permutations pair_query0048.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0181 pair0048
        181 48 25 2 8 0 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0181 pair_query0048
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 0 48 50
        136 1 10 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0134 ordered_query3266
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0428 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 48 0 50
        145 2 8 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0182 ordered_query0050
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 0 48 2
        145 2 17 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3350 ordered_query3218
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0495 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 48 0 2
        136 1 38 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3398 ordered_query0002
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1520 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0181_0113 :
    rowColumnCheck integerGrams directData pair0181 113 = true := by
  apply row_decoded_column integerGrams directData pair0181 pair0113
    113 pair_query0113.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0181 pair0113
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0181 pair0113
      2 50 1 47 0
      0 0 0 0
      pair_query0181.permutations pair_query0113.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0181 pair0113
        181 113 25 2 8 1 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0181 pair_query0113
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 1 47 50
        128 1 20 8 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0135 ordered_query3199
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0808 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 47 1 50
        153 2 1 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0181 ordered_query0117
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 1 47 2
        153 2 19 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3351 ordered_query3151
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0542 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 47 1 2
        128 1 18 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3397 ordered_query0069
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0750 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0181_0181 :
    rowColumnCheck integerGrams directData pair0181 181 = true := by
  apply row_decoded_column integerGrams directData pair0181 pair0181
    181 pair_query0181.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0181 pair0181
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0181 pair0181
      2 50 2 50 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0181.permutations pair_query0181.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0181 pair0181
        181 181 25 2 8 8 14
        1 1 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0181 pair_query0181
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0120 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 2 50 50
        0 0 2 50 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0136 ordered_query3400
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 50 2 50
        25 2 8 8 28
        1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0184 ordered_query0184
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 2 50 2
        25 2 19 19 28
        1 1 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query3352 ordered_query3352
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0551 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 50 2 2
        0 0 50 2 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query3400 ordered_query0136
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3352 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_0181_0244 :
    rowColumnCheck integerGrams directData pair0181 244 = true := by
  apply row_decoded_column integerGrams directData pair0181 pair0244
    244 pair_query0244.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0181 pair0244
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0181 pair0244
      2 50 3 49 (-184442809528552495319483134050)
      (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325)
      pair_query0181.permutations pair_query0244.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0181 pair0244
        181 244 25 2 8 9 14
        1 1 (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0181 pair_query0244
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 3 49 50
        8 1 20 28 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0137 ordered_query3333
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0828 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 49 3 50
        17 1 2 3 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0183 ordered_query0251
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 3 49 2
        17 1 13 12 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query3353 ordered_query3285
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0532 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 49 3 2
        8 1 38 30 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query3399 ordered_query0203
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1550 (by decide +kernel))
  · exact scalar030_02

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0181_0371 :
    rowColumnCheck integerGrams directData pair0181 371 = true := by
  apply row_decoded_column integerGrams directData pair0181 pair0371
    371 pair_query0371.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0181 pair0371
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0181 pair0371
      2 50 5 51 0
      0 0 0 0
      pair_query0181.permutations pair_query0371.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0181 pair0371
        181 371 25 2 8 2 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0181 pair_query0371
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 5 51 50
        132 2 8 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0139 ordered_query3467
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 51 5 50
        157 3 0 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0185 ordered_query0385
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 5 51 2
        157 3 10 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3355 ordered_query3419
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 51 5 2
        132 2 6 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3401 ordered_query0337
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0187 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0181_0610 :
    rowColumnCheck integerGrams directData pair0181 610 = true := by
  apply row_decoded_column integerGrams directData pair0181 pair0610
    610 pair_query0610.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0181 pair0610
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0181 pair0610
      2 50 9 52 0
      0 0 0 0
      pair_query0181.permutations pair_query0610.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0181 pair0610
        181 610 25 2 8 3 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0181 pair_query0610
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 9 52 50
        196 2 8 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0143 ordered_query3534
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 52 9 50
        221 3 0 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0186 ordered_query0653
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 9 52 2
        221 3 10 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3359 ordered_query3486
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 52 9 2
        196 2 6 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3402 ordered_query0605
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0187 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0181_0833 :
    rowColumnCheck integerGrams directData pair0181 833 = true := by
  apply row_decoded_column integerGrams directData pair0181 pair0833
    833 pair_query0833.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0181 pair0833
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0181 pair0833
      2 50 13 53 0
      0 0 0 0
      pair_query0181.permutations pair_query0833.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0181 pair0833
        181 833 25 2 8 4 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0181 pair_query0833
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 13 53 50
        192 2 8 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0147 ordered_query3601
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 53 13 50
        217 3 0 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0187 ordered_query0921
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 13 53 2
        217 3 10 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3363 ordered_query3553
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 53 13 2
        192 2 6 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3403 ordered_query0873
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0187 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0181_1040 :
    rowColumnCheck integerGrams directData pair0181 1040 = true := by
  apply row_decoded_column integerGrams directData pair0181 pair1040
    1040 pair_query1040.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0181 pair1040
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0181 pair1040
      2 50 17 54 0
      0 0 0 0
      pair_query0181.permutations pair_query1040.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0181 pair1040
        181 1040 25 2 8 5 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0181 pair_query1040
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 17 54 50
        130 2 8 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0151 ordered_query3668
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 54 17 50
        155 3 0 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0188 ordered_query1189
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 17 54 2
        155 3 10 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3367 ordered_query3620
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 54 17 2
        130 2 6 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3404 ordered_query1141
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0187 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0181_1363 :
    rowColumnCheck integerGrams directData pair0181 1363 = true := by
  apply row_decoded_column integerGrams directData pair0181 pair1363
    1363 pair_query1363.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0181 pair1363
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0181 pair1363
      2 50 24 55 0
      0 0 0 0
      pair_query0181.permutations pair_query1363.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0181 pair1363
        181 1363 25 2 8 6 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0181 pair_query1363
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 24 55 50
        162 2 8 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0158 ordered_query3735
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 55 24 50
        187 3 0 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0189 ordered_query1658
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 24 55 2
        187 3 10 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3374 ordered_query3687
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 55 24 2
        162 2 6 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3405 ordered_query1610
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0187 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0181_1637 :
    rowColumnCheck integerGrams directData pair0181 1637 = true := by
  apply row_decoded_column integerGrams directData pair0181 pair1637
    1637 pair_query1637.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0181 pair1637
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0181 pair1637
      2 50 31 56 0
      0 0 0 0
      pair_query0181.permutations pair_query1637.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0181 pair1637
        181 1637 25 2 8 7 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0181 pair_query1637
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 31 56 50
        160 2 8 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0165 ordered_query3802
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 56 31 50
        185 3 0 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0190 ordered_query2127
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 31 56 2
        185 3 10 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3381 ordered_query3754
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 56 31 2
        160 2 6 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3406 ordered_query2079
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0187 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0181_1834 :
    rowColumnCheck integerGrams directData pair0181 1834 = true := by
  apply row_decoded_column integerGrams directData pair0181 pair1834
    1834 pair_query1834.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0181 pair1834
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0181 pair1834
      2 50 37 58 181455657647865285794310501300
      (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730)
      pair_query0181.permutations pair_query1834.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0181 pair1834
        181 1834 25 2 8 10 14
        1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0181 pair_query1834
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0122 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 37 58 50
        137 2 1 26 28
        1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0171 ordered_query3936
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 58 37 50
        144 2 8 24 28
        (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query0192 ordered_query2529
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 37 58 2
        144 2 21 19 28
        (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query3387 ordered_query3888
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0607 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 58 37 2
        137 2 23 10 28
        (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query3408 ordered_query2481
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0654 (by decide +kernel))
  · exact scalar047_00

theorem coefficient_0181_1862 :
    rowColumnCheck integerGrams directData pair0181 1862 = true := by
  apply row_decoded_column integerGrams directData pair0181 pair1862
    1862 pair_query1862.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0181 pair1862
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0181 pair1862
      2 50 38 57 (-181455657647865285794310501300)
      34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675
      pair_query0181.permutations pair_query1862.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0181 pair1862
        181 1862 25 2 8 11 14
        1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0181 pair_query1862
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 38 57 50
        129 2 8 24 28
        (-1) 1 (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query0172 ordered_query3869
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 57 38 50
        152 2 1 26 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0191 ordered_query2596
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 38 57 2
        152 2 23 10 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query3388 ordered_query3821
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0654 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 57 38 2
        129 2 21 19 28
        1 (-1) (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query3407 ordered_query2548
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0607 (by decide +kernel))
  · exact scalar030_01

theorem coefficient_0181_1893 :
    rowColumnCheck integerGrams directData pair0181 1893 = true := by
  apply row_decoded_column integerGrams directData pair0181 pair1893
    1893 pair_query1893.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0181 pair1893
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0181 pair1893
      2 50 39 60 0
      0 0 0 0
      pair_query0181.permutations pair_query1893.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0181 pair1893
        181 1893 25 2 8 12 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0181 pair_query1893
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 39 60 50
        1 1 2 33 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0173 ordered_query4070
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 60 39 50
        24 2 8 26 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0194 ordered_query2663
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 39 60 2
        24 2 23 19 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3389 ordered_query4022
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0663 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 60 39 2
        1 1 23 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3410 ordered_query2615
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0932 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0181_1919 :
    rowColumnCheck integerGrams directData pair0181 1919 = true := by
  apply row_decoded_column integerGrams directData pair0181 pair1919
    1919 pair_query1919.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0181 pair1919
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0181 pair1919
      2 50 40 59 0
      0 0 0 0
      pair_query0181.permutations pair_query1919.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0181 pair1919
        181 1919 25 2 8 13 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0181 pair_query1919
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 40 59 50
        9 2 8 26 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0174 ordered_query4003
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 59 40 50
        16 1 2 33 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0193 ordered_query2730
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 40 59 2
        16 1 23 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3390 ordered_query3955
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0932 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 59 40 2
        9 2 23 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3409 ordered_query2682
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0663 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0182_0182 :
    rowColumnCheck integerGrams directData pair0182 182 = true := by
  apply row_decoded_column integerGrams directData pair0182 pair0182
    182 pair_query0182.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0182 pair0182
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0182 pair0182
      2 51 2 51 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0182.permutations pair_query0182.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0182 pair0182
        182 182 157 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0182 pair_query0182
        holo_map157 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 2 51 51
        0 0 2 51 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0136 ordered_query3468
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0185 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 51 2 51
        157 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0185 ordered_query0185
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 2 51 2
        157 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query3419 ordered_query3419
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 51 2 2
        0 0 51 2 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3468 ordered_query0136
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3419 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0182_0307 :
    rowColumnCheck integerGrams directData pair0182 307 = true := by
  apply row_decoded_column integerGrams directData pair0182 pair0307
    307 pair_query0307.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0182 pair0307
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0182 pair0307
      2 51 4 49 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0182.permutations pair_query0307.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0182 pair0307
        182 307 157 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0182 pair_query0307
        holo_map157 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 4 49 51
        140 2 1 6 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0138 ordered_query3334
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 49 4 51
        17 1 2 4 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0183 ordered_query0319
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 4 49 2
        17 1 14 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3421 ordered_query3285
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0572 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 49 4 2
        140 2 15 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3466 ordered_query0270
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0430 (by decide +kernel))
  · exact scalar030_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0182_0370 :
    rowColumnCheck integerGrams directData pair0182 370 = true := by
  apply row_decoded_column integerGrams directData pair0182 pair0370
    370 pair_query0370.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0182 pair0370
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0182 pair0370
      2 51 5 50 0
      0 0 0 0
      pair_query0182.permutations pair_query0370.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0182 pair0370
        182 370 157 3 0 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0182 pair_query0370
        holo_map157 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 5 50 51
        132 2 8 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0139 ordered_query3401
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 50 5 51
        25 2 8 2 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0184 ordered_query0386
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 5 50 2
        25 2 11 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3422 ordered_query3352
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0327 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 50 5 2
        132 2 15 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3467 ordered_query0337
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0439 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0182_0428 :
    rowColumnCheck integerGrams directData pair0182 428 = true := by
  apply row_decoded_column integerGrams directData pair0182 pair0428
    428 pair_query0428.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0182 pair0428
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0182 pair0428
      2 51 6 47 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0182.permutations pair_query0428.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0182 pair0428
        182 428 157 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0182 pair_query0428
        holo_map157 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 6 47 51
        4 1 2 8 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0140 ordered_query3200
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 47 6 51
        153 2 1 2 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0181 ordered_query0453
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 6 47 2
        153 2 11 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3423 ordered_query3151
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 47 6 2
        4 1 18 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3464 ordered_query0404
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0732 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0182_0489 :
    rowColumnCheck integerGrams directData pair0182 489 = true := by
  apply row_decoded_column integerGrams directData pair0182 pair0489
    489 pair_query0489.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0182 pair0489
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0182 pair0489
      2 51 7 48 0
      0 0 0 0
      pair_query0182.permutations pair_query0489.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0182 pair0489
        182 489 157 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0182 pair_query0489
        holo_map157 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 7 48 51
        12 2 8 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0141 ordered_query3267
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 48 7 51
        145 2 8 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0182 ordered_query0520
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 7 48 2
        145 2 11 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3424 ordered_query3218
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0327 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 48 7 2
        12 2 15 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3465 ordered_query0471
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0439 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0182_0668 :
    rowColumnCheck integerGrams directData pair0182 668 = true := by
  apply row_decoded_column integerGrams directData pair0182 pair0668
    668 pair_query0668.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0182 pair0668
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0182 pair0668
      2 51 10 53 0
      0 0 0 0
      pair_query0182.permutations pair_query0668.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0182 pair0668
        182 668 157 3 0 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0182 pair_query0668
        holo_map157 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 10 53 51
        68 1 2 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0144 ordered_query3602
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 53 10 51
        217 3 0 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0187 ordered_query0721
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 10 53 2
        217 3 13 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3427 ordered_query3553
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 53 10 2
        68 1 28 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3470 ordered_query0672
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1132 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0182_0885 :
    rowColumnCheck integerGrams directData pair0182 885 = true := by
  apply row_decoded_column integerGrams directData pair0182 pair0885
    885 pair_query0885.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0182 pair0885
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0182 pair0885
      2 51 14 52 0
      0 0 0 0
      pair_query0182.permutations pair_query0885.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0182 pair0885
        182 885 157 3 0 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0182 pair_query0885
        holo_map157 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 14 52 51
        64 1 2 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0148 ordered_query3535
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0108 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 52 14 51
        221 3 0 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0186 ordered_query0989
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 14 52 2
        221 3 12 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3431 ordered_query3486
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 52 14 2
        64 1 38 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3469 ordered_query0940
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1532 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0182_1894 :
    rowColumnCheck integerGrams directData pair0182 1894 = true := by
  apply row_decoded_column integerGrams directData pair0182 pair1894
    1894 pair_query1894.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0182 pair1894
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0182 pair1894
      2 51 39 61 0
      0 0 0 0
      pair_query0182.permutations pair_query1894.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0182 pair1894
        182 1894 157 3 0 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0182 pair_query1894
        holo_map157 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 39 61 51
        1 1 2 34 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0173 ordered_query4138
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 61 39 51
        156 3 0 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0195 ordered_query2664
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 39 61 2
        156 3 15 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3456 ordered_query4089
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 61 39 2
        1 1 24 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3478 ordered_query2615
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0972 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0182_1945 :
    rowColumnCheck integerGrams directData pair0182 1945 = true := by
  apply row_decoded_column integerGrams directData pair0182 pair1945
    1945 pair_query1945.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0182 pair1945
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0182 pair1945
      2 51 41 59 0
      0 0 0 0
      pair_query0182.permutations pair_query1945.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0182 pair1945
        182 1945 157 3 0 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0182 pair_query1945
        holo_map157 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 41 59 51
        141 3 0 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0175 ordered_query4004
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 59 41 51
        16 1 2 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0193 ordered_query2798
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 41 59 2
        16 1 24 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3458 ordered_query3955
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0972 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 59 41 2
        141 3 15 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3476 ordered_query2749
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0183_0183 :
    rowColumnCheck integerGrams directData pair0183 183 = true := by
  apply row_decoded_column integerGrams directData pair0183 pair0183
    183 pair_query0183.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0183 pair0183
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0183 pair0183
      2 52 2 52 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0183.permutations pair_query0183.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0183 pair0183
        183 183 221 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0183 pair_query0183
        holo_map221 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 2 52 52
        0 0 2 52 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0136 ordered_query3536
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0186 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 52 2 52
        221 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0186 ordered_query0186
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 2 52 2
        221 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query3486 ordered_query3486
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 52 2 2
        0 0 52 2 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3536 ordered_query0136
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3486 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0183_0434 :
    rowColumnCheck integerGrams directData pair0183 434 = true := by
  apply row_decoded_column integerGrams directData pair0183 pair0434
    434 pair_query0434.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0183 pair0434
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0183 pair0434
      2 52 6 53 0
      0 0 0 0
      pair_query0183.permutations pair_query0434.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0183 pair0434
        183 434 221 3 0 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0183 pair_query0434
        holo_map221 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 6 53 52
        4 1 2 38 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0140 ordered_query3603
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 53 6 52
        217 3 0 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0187 ordered_query0454
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 6 53 2
        217 3 12 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3490 ordered_query3553
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 53 6 2
        4 1 28 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3537 ordered_query0404
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1132 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0183_0549 :
    rowColumnCheck integerGrams directData pair0183 549 = true := by
  apply row_decoded_column integerGrams directData pair0183 pair0549
    549 pair_query0549.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0183 pair0549
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0183 pair0549
      2 52 8 49 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0183.permutations pair_query0549.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0183 pair0549
        183 549 221 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0183 pair_query0549
        holo_map221 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 8 49 52
        204 2 1 6 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0142 ordered_query3335
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 49 8 52
        17 1 2 5 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0183 ordered_query0588
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 8 49 2
        17 1 15 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3492 ordered_query3285
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0612 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 49 8 2
        204 2 15 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3533 ordered_query0538
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0430 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0183_0608 :
    rowColumnCheck integerGrams directData pair0183 608 = true := by
  apply row_decoded_column integerGrams directData pair0183 pair0608
    608 pair_query0608.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0183 pair0608
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0183 pair0608
      2 52 9 50 0
      0 0 0 0
      pair_query0183.permutations pair_query0608.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0183 pair0608
        183 608 221 3 0 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0183 pair_query0608
        holo_map221 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 9 50 52
        196 2 8 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0143 ordered_query3402
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 50 9 52
        25 2 8 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0184 ordered_query0655
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 9 50 2
        25 2 12 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3493 ordered_query3352
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0355 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 50 9 2
        196 2 15 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3534 ordered_query0605
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0439 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0183_0662 :
    rowColumnCheck integerGrams directData pair0183 662 = true := by
  apply row_decoded_column integerGrams directData pair0183 pair0662
    662 pair_query0662.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0183 pair0662
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0183 pair0662
      2 52 10 47 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0183.permutations pair_query0662.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0183 pair0662
        183 662 221 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0183 pair_query0662
        holo_map221 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 10 47 52
        68 1 2 8 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0144 ordered_query3201
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 47 10 52
        153 2 1 3 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0181 ordered_query0722
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 10 47 2
        153 2 12 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3494 ordered_query3151
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0346 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 47 10 2
        68 1 18 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3531 ordered_query0672
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0732 (by decide +kernel))
  · exact scalar030_03

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0183_0719 :
    rowColumnCheck integerGrams directData pair0183 719 = true := by
  apply row_decoded_column integerGrams directData pair0183 pair0719
    719 pair_query0719.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0183 pair0719
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0183 pair0719
      2 52 11 48 0
      0 0 0 0
      pair_query0183.permutations pair_query0719.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0183 pair0719
        183 719 221 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0183 pair_query0719
        holo_map221 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 11 48 52
        76 2 8 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0145 ordered_query3268
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 48 11 52
        145 2 8 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0182 ordered_query0789
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 11 48 2
        145 2 12 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3495 ordered_query3218
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0355 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 48 11 2
        76 2 15 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3532 ordered_query0739
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0439 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0183_0884 :
    rowColumnCheck integerGrams directData pair0183 884 = true := by
  apply row_decoded_column integerGrams directData pair0183 pair0884
    884 pair_query0884.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0183 pair0884
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0183 pair0884
      2 52 14 51 0
      0 0 0 0
      pair_query0183.permutations pair_query0884.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0183 pair0884
        183 884 221 3 0 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0183 pair_query0884
        holo_map221 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 14 51 52
        64 1 2 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0148 ordered_query3469
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 51 14 52
        157 3 0 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0185 ordered_query0990
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 14 51 2
        157 3 12 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3498 ordered_query3419
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 51 14 2
        64 1 28 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3535 ordered_query0940
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1132 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0183_1895 :
    rowColumnCheck integerGrams directData pair0183 1895 = true := by
  apply row_decoded_column integerGrams directData pair0183 pair1895
    1895 pair_query1895.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0183 pair1895
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0183 pair1895
      2 52 39 62 0
      0 0 0 0
      pair_query0183.permutations pair_query1895.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0183 pair1895
        183 1895 221 3 0 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0183 pair_query1895
        holo_map221 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 39 62 52
        1 1 2 35 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0173 ordered_query4206
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 62 39 52
        220 3 0 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0196 ordered_query2665
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 39 62 2
        220 3 15 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3523 ordered_query4156
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 62 39 2
        1 1 25 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3546 ordered_query2615
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1012 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0183_1970 :
    rowColumnCheck integerGrams directData pair0183 1970 = true := by
  apply row_decoded_column integerGrams directData pair0183 pair1970
    1970 pair_query1970.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0183 pair1970
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0183 pair1970
      2 52 42 59 0
      0 0 0 0
      pair_query0183.permutations pair_query1970.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0183 pair1970
        183 1970 221 3 0 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0183 pair_query1970
        holo_map221 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 42 59 52
        205 3 0 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0176 ordered_query4005
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 59 42 52
        16 1 2 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0193 ordered_query2866
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 42 59 2
        16 1 25 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3526 ordered_query3955
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 59 42 2
        205 3 15 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3543 ordered_query2816
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0184_0184 :
    rowColumnCheck integerGrams directData pair0184 184 = true := by
  apply row_decoded_column integerGrams directData pair0184 pair0184
    184 pair_query0184.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0184 pair0184
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0184 pair0184
      2 53 2 53 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0184.permutations pair_query0184.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0184 pair0184
        184 184 217 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0184 pair_query0184
        holo_map217 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 2 53 53
        0 0 2 53 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0136 ordered_query3604
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 53 2 53
        217 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0187 ordered_query0187
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 2 53 2
        217 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query3553 ordered_query3553
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 53 2 2
        0 0 53 2 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3604 ordered_query0136
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3553 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0184_0433 :
    rowColumnCheck integerGrams directData pair0184 433 = true := by
  apply row_decoded_column integerGrams directData pair0184 pair0433
    433 pair_query0433.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0184 pair0433
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0184 pair0433
      2 53 6 52 0
      0 0 0 0
      pair_query0184.permutations pair_query0433.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0184 pair0433
        184 433 217 3 0 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0184 pair_query0433
        holo_map217 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 6 52 53
        4 1 2 28 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0140 ordered_query3537
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0108 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 52 6 53
        221 3 0 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0186 ordered_query0455
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 6 52 2
        221 3 13 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3557 ordered_query3486
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 52 6 2
        4 1 38 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3603 ordered_query0404
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1532 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0184_0666 :
    rowColumnCheck integerGrams directData pair0184 666 = true := by
  apply row_decoded_column integerGrams directData pair0184 pair0666
    666 pair_query0666.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0184 pair0666
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0184 pair0666
      2 53 10 51 0
      0 0 0 0
      pair_query0184.permutations pair_query0666.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0184 pair0666
        184 666 217 3 0 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0184 pair_query0666
        holo_map217 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 10 51 53
        68 1 2 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0144 ordered_query3470
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0108 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 51 10 53
        157 3 0 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0185 ordered_query0723
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 10 51 2
        157 3 13 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3561 ordered_query3419
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 51 10 2
        68 1 38 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3602 ordered_query0672
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1532 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0184_0775 :
    rowColumnCheck integerGrams directData pair0184 775 = true := by
  apply row_decoded_column integerGrams directData pair0184 pair0775
    775 pair_query0775.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0184 pair0775
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0184 pair0775
      2 53 12 49 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0184.permutations pair_query0775.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0184 pair0775
        184 775 217 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0184 pair_query0775
        holo_map217 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 12 49 53
        200 2 1 6 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0146 ordered_query3336
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 49 12 53
        17 1 2 6 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0183 ordered_query0857
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 12 49 2
        17 1 16 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3563 ordered_query3285
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0652 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 49 12 2
        200 2 15 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3600 ordered_query0806
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0430 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0184_0830 :
    rowColumnCheck integerGrams directData pair0184 830 = true := by
  apply row_decoded_column integerGrams directData pair0184 pair0830
    830 pair_query0830.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0184 pair0830
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0184 pair0830
      2 53 13 50 0
      0 0 0 0
      pair_query0184.permutations pair_query0830.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0184 pair0830
        184 830 217 3 0 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0184 pair_query0830
        holo_map217 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 13 50 53
        192 2 8 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0147 ordered_query3403
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 50 13 53
        25 2 8 4 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0184 ordered_query0924
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 13 50 2
        25 2 13 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3564 ordered_query3352
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0383 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 50 13 2
        192 2 15 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3601 ordered_query0873
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0439 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0184_0880 :
    rowColumnCheck integerGrams directData pair0184 880 = true := by
  apply row_decoded_column integerGrams directData pair0184 pair0880
    880 pair_query0880.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0184 pair0880
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0184 pair0880
      2 53 14 47 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0184.permutations pair_query0880.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0184 pair0880
        184 880 217 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0184 pair_query0880
        holo_map217 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 14 47 53
        64 1 2 8 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0148 ordered_query3202
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 47 14 53
        153 2 1 4 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0181 ordered_query0991
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 14 47 2
        153 2 13 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3565 ordered_query3151
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0374 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 47 14 2
        64 1 18 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3598 ordered_query0940
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0732 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0184_0933 :
    rowColumnCheck integerGrams directData pair0184 933 = true := by
  apply row_decoded_column integerGrams directData pair0184 pair0933
    933 pair_query0933.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0184 pair0933
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0184 pair0933
      2 53 15 48 0
      0 0 0 0
      pair_query0184.permutations pair_query0933.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0184 pair0933
        184 933 217 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0184 pair_query0933
        holo_map217 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 15 48 53
        72 2 8 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0149 ordered_query3269
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 48 15 53
        145 2 8 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0182 ordered_query1058
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 15 48 2
        145 2 13 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3566 ordered_query3218
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0383 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 48 15 2
        72 2 15 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3599 ordered_query1007
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0439 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0184_1896 :
    rowColumnCheck integerGrams directData pair0184 1896 = true := by
  apply row_decoded_column integerGrams directData pair0184 pair1896
    1896 pair_query1896.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0184 pair1896
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0184 pair1896
      2 53 39 63 0
      0 0 0 0
      pair_query0184.permutations pair_query1896.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0184 pair1896
        184 1896 217 3 0 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0184 pair_query1896
        holo_map217 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 39 63 53
        1 1 2 36 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0173 ordered_query4274
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 63 39 53
        216 3 0 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0197 ordered_query2666
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 39 63 2
        216 3 15 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3590 ordered_query4223
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 63 39 2
        1 1 26 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3614 ordered_query2615
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1052 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0184_1994 :
    rowColumnCheck integerGrams directData pair0184 1994 = true := by
  apply row_decoded_column integerGrams directData pair0184 pair1994
    1994 pair_query1994.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0184 pair1994
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0184 pair1994
      2 53 43 59 0
      0 0 0 0
      pair_query0184.permutations pair_query1994.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0184 pair1994
        184 1994 217 3 0 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0184 pair_query1994
        holo_map217 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 43 59 53
        201 3 0 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0177 ordered_query4006
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 59 43 53
        16 1 2 36 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0193 ordered_query2934
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 43 59 2
        16 1 26 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3594 ordered_query3955
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 59 43 2
        201 3 15 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3610 ordered_query2883
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0185_0185 :
    rowColumnCheck integerGrams directData pair0185 185 = true := by
  apply row_decoded_column integerGrams directData pair0185 pair0185
    185 pair_query0185.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0185 pair0185
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0185 pair0185
      2 54 2 54 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0185.permutations pair_query0185.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0185 pair0185
        185 185 155 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0185 pair_query0185
        holo_map155 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 2 54 54
        0 0 2 54 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0136 ordered_query3672
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 54 2 54
        155 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0188 ordered_query0188
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 2 54 2
        155 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query3620 ordered_query3620
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 54 2 2
        0 0 54 2 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3672 ordered_query0136
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3620 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0185_0985 :
    rowColumnCheck integerGrams directData pair0185 985 = true := by
  apply row_decoded_column integerGrams directData pair0185 pair0985
    985 pair_query0985.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0185 pair0985
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0185 pair0985
      2 54 16 49 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0185.permutations pair_query0985.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0185 pair0985
        185 985 155 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0185 pair_query0985
        holo_map155 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 16 49 54
        138 2 1 6 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0150 ordered_query3337
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 49 16 54
        17 1 2 7 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0183 ordered_query1126
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 16 49 2
        17 1 17 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3634 ordered_query3285
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0692 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 49 16 2
        138 2 15 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3667 ordered_query1074
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0430 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0185_1036 :
    rowColumnCheck integerGrams directData pair0185 1036 = true := by
  apply row_decoded_column integerGrams directData pair0185 pair1036
    1036 pair_query1036.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0185 pair1036
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0185 pair1036
      2 54 17 50 0
      0 0 0 0
      pair_query0185.permutations pair_query1036.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0185 pair1036
        185 1036 155 3 0 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0185 pair_query1036
        holo_map155 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 17 50 54
        130 2 8 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0151 ordered_query3404
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 50 17 54
        25 2 8 5 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0184 ordered_query1193
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 17 50 2
        25 2 14 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3635 ordered_query3352
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0411 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 50 17 2
        130 2 15 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3668 ordered_query1141
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0439 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0185_1082 :
    rowColumnCheck integerGrams directData pair0185 1082 = true := by
  apply row_decoded_column integerGrams directData pair0185 pair1082
    1082 pair_query1082.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0185 pair1082
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0185 pair1082
      2 54 18 47 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0185.permutations pair_query1082.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0185 pair1082
        185 1082 155 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0185 pair_query1082
        holo_map155 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 18 47 54
        2 1 2 8 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0152 ordered_query3203
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 47 18 54
        153 2 1 5 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0181 ordered_query1260
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 18 47 2
        153 2 14 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3636 ordered_query3151
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0402 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 47 18 2
        2 1 18 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3665 ordered_query1208
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0732 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0185_1131 :
    rowColumnCheck integerGrams directData pair0185 1131 = true := by
  apply row_decoded_column integerGrams directData pair0185 pair1131
    1131 pair_query1131.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0185 pair1131
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0185 pair1131
      2 54 19 48 0
      0 0 0 0
      pair_query0185.permutations pair_query1131.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0185 pair1131
        185 1131 155 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0185 pair_query1131
        holo_map155 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 19 48 54
        10 2 8 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0153 ordered_query3270
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 48 19 54
        145 2 8 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0182 ordered_query1327
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 19 48 2
        145 2 14 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3637 ordered_query3218
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0411 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 48 19 2
        10 2 15 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3666 ordered_query1275
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0439 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0185_1406 :
    rowColumnCheck integerGrams directData pair0185 1406 = true := by
  apply row_decoded_column integerGrams directData pair0185 pair1406
    1406 pair_query1406.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0185 pair1406
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0185 pair1406
      2 54 25 56 0
      0 0 0 0
      pair_query0185.permutations pair_query1406.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0185 pair1406
        185 1406 155 3 0 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0185 pair_query1406
        holo_map155 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 25 56 54
        34 1 2 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0159 ordered_query3806
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 56 25 54
        185 3 0 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0190 ordered_query1729
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 25 56 2
        185 3 13 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3643 ordered_query3754
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 56 25 2
        34 1 28 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3674 ordered_query1677
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1132 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0185_1671 :
    rowColumnCheck integerGrams directData pair0185 1671 = true := by
  apply row_decoded_column integerGrams directData pair0185 pair1671
    1671 pair_query1671.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0185 pair1671
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0185 pair1671
      2 54 32 55 0
      0 0 0 0
      pair_query0185.permutations pair_query1671.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0185 pair1671
        185 1671 155 3 0 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0185 pair_query1671
        holo_map155 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 32 55 54
        32 1 2 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0166 ordered_query3739
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0108 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 55 32 54
        187 3 0 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0189 ordered_query2198
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 32 55 2
        187 3 12 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3650 ordered_query3687
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 55 32 2
        32 1 38 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3673 ordered_query2146
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1532 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0185_1897 :
    rowColumnCheck integerGrams directData pair0185 1897 = true := by
  apply row_decoded_column integerGrams directData pair0185 pair1897
    1897 pair_query1897.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0185 pair1897
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0185 pair1897
      2 54 39 64 0
      0 0 0 0
      pair_query0185.permutations pair_query1897.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0185 pair1897
        185 1897 155 3 0 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0185 pair_query1897
        holo_map155 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 39 64 54
        1 1 2 37 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0173 ordered_query4342
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 64 39 54
        154 3 0 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0198 ordered_query2667
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 39 64 2
        154 3 15 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3657 ordered_query4290
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 64 39 2
        1 1 27 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3682 ordered_query2615
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1092 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0185_2017 :
    rowColumnCheck integerGrams directData pair0185 2017 = true := by
  apply row_decoded_column integerGrams directData pair0185 pair2017
    2017 pair_query2017.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0185 pair2017
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0185 pair2017
      2 54 44 59 0
      0 0 0 0
      pair_query0185.permutations pair_query2017.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0185 pair2017
        185 2017 155 3 0 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0185 pair_query2017
        holo_map155 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 44 59 54
        139 3 0 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0178 ordered_query4007
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 59 44 54
        16 1 2 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0193 ordered_query3002
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 44 59 2
        16 1 27 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3662 ordered_query3955
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 59 44 2
        139 3 15 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3677 ordered_query2950
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0186_0186 :
    rowColumnCheck integerGrams directData pair0186 186 = true := by
  apply row_decoded_column integerGrams directData pair0186 pair0186
    186 pair_query0186.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0186 pair0186
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0186 pair0186
      2 55 2 55 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0186.permutations pair_query0186.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0186 pair0186
        186 186 187 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0186 pair_query0186
        holo_map187 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 2 55 55
        0 0 2 55 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0136 ordered_query3740
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 55 2 55
        187 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0189 ordered_query0189
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 2 55 2
        187 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query3687 ordered_query3687
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 55 2 2
        0 0 55 2 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3740 ordered_query0136
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3687 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0186_1091 :
    rowColumnCheck integerGrams directData pair0186 1091 = true := by
  apply row_decoded_column integerGrams directData pair0186 pair1091
    1091 pair_query1091.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0186 pair1091
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0186 pair1091
      2 55 18 56 0
      0 0 0 0
      pair_query0186.permutations pair_query1091.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0186 pair1091
        186 1091 187 3 0 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0186 pair_query1091
        holo_map187 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 18 56 55
        2 1 2 38 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0152 ordered_query3807
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 56 18 55
        185 3 0 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0190 ordered_query1261
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 18 56 2
        185 3 12 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3703 ordered_query3754
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 56 18 2
        2 1 28 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3741 ordered_query1208
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1132 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0186_1314 :
    rowColumnCheck integerGrams directData pair0186 1314 = true := by
  apply row_decoded_column integerGrams directData pair0186 pair1314
    1314 pair_query1314.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0186 pair1314
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0186 pair1314
      2 55 23 49 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0186.permutations pair_query1314.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0186 pair1314
        186 1314 187 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0186 pair_query1314
        holo_map187 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 23 49 55
        170 2 1 6 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0157 ordered_query3338
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 49 23 55
        17 1 2 8 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0183 ordered_query1596
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 23 49 2
        17 1 18 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3708 ordered_query3285
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0732 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 49 23 2
        170 2 15 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3734 ordered_query1543
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0430 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0186_1358 :
    rowColumnCheck integerGrams directData pair0186 1358 = true := by
  apply row_decoded_column integerGrams directData pair0186 pair1358
    1358 pair_query1358.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0186 pair1358
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0186 pair1358
      2 55 24 50 0
      0 0 0 0
      pair_query0186.permutations pair_query1358.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0186 pair1358
        186 1358 187 3 0 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0186 pair_query1358
        holo_map187 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 24 50 55
        162 2 8 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0158 ordered_query3405
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 50 24 55
        25 2 8 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0184 ordered_query1663
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 24 50 2
        25 2 15 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3709 ordered_query3352
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0439 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 50 24 2
        162 2 15 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3735 ordered_query1610
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0439 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0186_1397 :
    rowColumnCheck integerGrams directData pair0186 1397 = true := by
  apply row_decoded_column integerGrams directData pair0186 pair1397
    1397 pair_query1397.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0186 pair1397
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0186 pair1397
      2 55 25 47 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0186.permutations pair_query1397.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0186 pair1397
        186 1397 187 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0186 pair_query1397
        holo_map187 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 25 47 55
        34 1 2 8 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0159 ordered_query3204
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 47 25 55
        153 2 1 6 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0181 ordered_query1730
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 25 47 2
        153 2 15 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3710 ordered_query3151
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0430 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 47 25 2
        34 1 18 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3732 ordered_query1677
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0732 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0186_1439 :
    rowColumnCheck integerGrams directData pair0186 1439 = true := by
  apply row_decoded_column integerGrams directData pair0186 pair1439
    1439 pair_query1439.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0186 pair1439
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0186 pair1439
      2 55 26 48 0
      0 0 0 0
      pair_query0186.permutations pair_query1439.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0186 pair1439
        186 1439 187 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0186 pair_query1439
        holo_map187 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 26 48 55
        42 2 8 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0160 ordered_query3271
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 48 26 55
        145 2 8 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0182 ordered_query1797
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 26 48 2
        145 2 15 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3711 ordered_query3218
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0439 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 48 26 2
        42 2 15 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3733 ordered_query1744
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0439 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0186_1670 :
    rowColumnCheck integerGrams directData pair0186 1670 = true := by
  apply row_decoded_column integerGrams directData pair0186 pair1670
    1670 pair_query1670.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0186 pair1670
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0186 pair1670
      2 55 32 54 0
      0 0 0 0
      pair_query0186.permutations pair_query1670.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0186 pair1670
        186 1670 187 3 0 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0186 pair_query1670
        holo_map187 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 32 54 55
        32 1 2 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0166 ordered_query3673
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 54 32 55
        155 3 0 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0188 ordered_query2199
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 32 54 2
        155 3 12 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3717 ordered_query3620
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 54 32 2
        32 1 28 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3739 ordered_query2146
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1132 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0186_1898 :
    rowColumnCheck integerGrams directData pair0186 1898 = true := by
  apply row_decoded_column integerGrams directData pair0186 pair1898
    1898 pair_query1898.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0186 pair1898
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0186 pair1898
      2 55 39 65 0
      0 0 0 0
      pair_query0186.permutations pair_query1898.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0186 pair1898
        186 1898 187 3 0 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0186 pair_query1898
        holo_map187 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 39 65 55
        1 1 2 38 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0173 ordered_query4410
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 65 39 55
        186 3 0 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0199 ordered_query2668
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 39 65 2
        186 3 15 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3724 ordered_query4357
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 65 39 2
        1 1 28 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3750 ordered_query2615
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1132 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0186_2039 :
    rowColumnCheck integerGrams directData pair0186 2039 = true := by
  apply row_decoded_column integerGrams directData pair0186 pair2039
    2039 pair_query2039.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0186 pair2039
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0186 pair2039
      2 55 45 59 0
      0 0 0 0
      pair_query0186.permutations pair_query2039.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0186 pair2039
        186 2039 187 3 0 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0186 pair_query2039
        holo_map187 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 45 59 55
        171 3 0 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0179 ordered_query4008
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 59 45 55
        16 1 2 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0193 ordered_query3070
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 45 59 2
        16 1 28 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3730 ordered_query3955
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 59 45 2
        171 3 15 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3744 ordered_query3017
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0187_0187 :
    rowColumnCheck integerGrams directData pair0187 187 = true := by
  apply row_decoded_column integerGrams directData pair0187 pair0187
    187 pair_query0187.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0187 pair0187
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0187 pair0187
      2 56 2 56 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0187.permutations pair_query0187.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0187 pair0187
        187 187 185 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0187 pair_query0187
        holo_map185 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 2 56 56
        0 0 2 56 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0136 ordered_query3808
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 56 2 56
        185 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0190 ordered_query0190
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 2 56 2
        185 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query3754 ordered_query3754
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 56 2 2
        0 0 56 2 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3808 ordered_query0136
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3754 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0187_1090 :
    rowColumnCheck integerGrams directData pair0187 1090 = true := by
  apply row_decoded_column integerGrams directData pair0187 pair1090
    1090 pair_query1090.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0187 pair1090
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0187 pair1090
      2 56 18 55 0
      0 0 0 0
      pair_query0187.permutations pair_query1090.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0187 pair1090
        187 1090 185 3 0 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0187 pair_query1090
        holo_map185 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 18 55 56
        2 1 2 28 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0152 ordered_query3741
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0108 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 55 18 56
        187 3 0 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0189 ordered_query1262
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 18 55 2
        187 3 13 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3770 ordered_query3687
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 55 18 2
        2 1 38 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3807 ordered_query1208
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1532 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0187_1404 :
    rowColumnCheck integerGrams directData pair0187 1404 = true := by
  apply row_decoded_column integerGrams directData pair0187 pair1404
    1404 pair_query1404.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0187 pair1404
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0187 pair1404
      2 56 25 54 0
      0 0 0 0
      pair_query0187.permutations pair_query1404.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0187 pair1404
        187 1404 185 3 0 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0187 pair_query1404
        holo_map185 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 25 54 56
        34 1 2 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0159 ordered_query3674
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0108 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 54 25 56
        155 3 0 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0188 ordered_query1731
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 25 54 2
        155 3 13 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3777 ordered_query3620
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 54 25 2
        34 1 38 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3806 ordered_query1677
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1532 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0187_1594 :
    rowColumnCheck integerGrams directData pair0187 1594 = true := by
  apply row_decoded_column integerGrams directData pair0187 pair1594
    1594 pair_query1594.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0187 pair1594
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0187 pair1594
      2 56 30 49 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0187.permutations pair_query1594.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0187 pair1594
        187 1594 185 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0187 pair_query1594
        holo_map185 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 30 49 56
        168 2 1 6 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0164 ordered_query3339
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 49 30 56
        17 1 2 9 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0183 ordered_query2066
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 30 49 2
        17 1 19 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3782 ordered_query3285
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0772 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 49 30 2
        168 2 15 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3801 ordered_query2012
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0430 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0187_1631 :
    rowColumnCheck integerGrams directData pair0187 1631 = true := by
  apply row_decoded_column integerGrams directData pair0187 pair1631
    1631 pair_query1631.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0187 pair1631
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0187 pair1631
      2 56 31 50 0
      0 0 0 0
      pair_query0187.permutations pair_query1631.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0187 pair1631
        187 1631 185 3 0 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0187 pair_query1631
        holo_map185 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 31 50 56
        160 2 8 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0165 ordered_query3406
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 50 31 56
        25 2 8 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0184 ordered_query2133
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 31 50 2
        25 2 16 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3783 ordered_query3352
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0467 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 50 31 2
        160 2 15 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3802 ordered_query2079
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0439 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0187_1663 :
    rowColumnCheck integerGrams directData pair0187 1663 = true := by
  apply row_decoded_column integerGrams directData pair0187 pair1663
    1663 pair_query1663.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0187 pair1663
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0187 pair1663
      2 56 32 47 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0187.permutations pair_query1663.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0187 pair1663
        187 1663 185 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0187 pair_query1663
        holo_map185 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 32 47 56
        32 1 2 8 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0166 ordered_query3205
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 47 32 56
        153 2 1 7 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0181 ordered_query2200
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 32 47 2
        153 2 16 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3784 ordered_query3151
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0458 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 47 32 2
        32 1 18 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3799 ordered_query2146
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0732 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0187_1698 :
    rowColumnCheck integerGrams directData pair0187 1698 = true := by
  apply row_decoded_column integerGrams directData pair0187 pair1698
    1698 pair_query1698.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0187 pair1698
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0187 pair1698
      2 56 33 48 0
      0 0 0 0
      pair_query0187.permutations pair_query1698.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0187 pair1698
        187 1698 185 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0187 pair_query1698
        holo_map185 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 33 48 56
        40 2 8 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0167 ordered_query3272
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 48 33 56
        145 2 8 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0182 ordered_query2267
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 33 48 2
        145 2 16 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3785 ordered_query3218
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0467 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 48 33 2
        40 2 15 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3800 ordered_query2213
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0439 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0187_1899 :
    rowColumnCheck integerGrams directData pair0187 1899 = true := by
  apply row_decoded_column integerGrams directData pair0187 pair1899
    1899 pair_query1899.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0187 pair1899
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0187 pair1899
      2 56 39 66 0
      0 0 0 0
      pair_query0187.permutations pair_query1899.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0187 pair1899
        187 1899 185 3 0 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0187 pair_query1899
        holo_map185 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 39 66 56
        1 1 2 39 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0173 ordered_query4478
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 66 39 56
        184 3 0 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0200 ordered_query2669
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 39 66 2
        184 3 15 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3791 ordered_query4424
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 66 39 2
        1 1 29 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3818 ordered_query2615
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1172 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0187_2060 :
    rowColumnCheck integerGrams directData pair0187 2060 = true := by
  apply row_decoded_column integerGrams directData pair0187 pair2060
    2060 pair_query2060.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0187 pair2060
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0187 pair2060
      2 56 46 59 0
      0 0 0 0
      pair_query0187.permutations pair_query2060.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0187 pair2060
        187 2060 185 3 0 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0187 pair_query2060
        holo_map185 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 46 59 56
        169 3 0 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0180 ordered_query4009
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 59 46 56
        16 1 2 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0193 ordered_query3138
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 46 59 2
        16 1 29 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3798 ordered_query3955
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 59 46 2
        169 3 15 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3811 ordered_query3084
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0188_0059 :
    rowColumnCheck integerGrams directData pair0188 59 = true := by
  apply row_decoded_column integerGrams directData pair0188 pair0059
    59 pair_query0059.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0188 pair0059
    23865452385123749400000000000 0 4
    (67398836537597635182308316120 + ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0188 pair0059
      2 57 0 59 67398836537597635182308316120
      (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110)
      pair_query0188.permutations pair_query0059.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0188 pair0059
        188 59 152 2 1 0 14
        1 1 67398836537597635182308316120 67398836537597635182308316120
        _ _ IntegerQuarticData.holo2 pair_query0188 pair_query0059
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 0 59 57
        136 1 10 19 40
        1 1 (-39631453122590399246896669950) (-39631453122590399246896669950) IntegerQuarticData.mixed1
        ordered_query0134 ordered_query4010
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0419 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 59 0 57
        16 1 2 0 40
        1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1
        ordered_query0193 ordered_query0057
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 0 59 2
        16 1 10 12 40
        1 1 (-39631453122590399246896669950) (-39631453122590399246896669950) IntegerQuarticData.mixed1
        ordered_query3819 ordered_query3955
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0412 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 59 0 2
        136 1 9 0 40
        1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1
        ordered_query3878 ordered_query0002
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0360 (by decide +kernel))
  · exact scalar030_05

theorem coefficient_0188_0126 :
    rowColumnCheck integerGrams directData pair0188 126 = true := by
  apply row_decoded_column integerGrams directData pair0188 pair0126
    126 pair_query0126.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0188 pair0126
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0188 pair0126
      2 57 1 60 0
      0 0 0 0
      pair_query0188.permutations pair_query0126.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0188 pair0126
        188 126 152 2 1 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0188 pair_query0126
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 1 60 57
        128 1 20 19 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0135 ordered_query4077
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0819 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 60 1 57
        24 2 8 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0194 ordered_query0124
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 1 60 2
        24 2 10 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3820 ordered_query4022
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 60 1 2
        128 1 9 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3879 ordered_query0069
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0390 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0188_0188 :
    rowColumnCheck integerGrams directData pair0188 188 = true := by
  apply row_decoded_column integerGrams directData pair0188 pair0188
    188 pair_query0188.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0188 pair0188
    23865452385123749400000000000 16 4
    (59470379323669476077822786880 + (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0188 pair0188
      2 57 2 57 59470379323669476077822786880
      47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960
      pair_query0188.permutations pair_query0188.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0188 pair0188
        188 188 152 2 1 1 14
        1 1 59470379323669476077822786880 59470379323669476077822786880
        _ _ IntegerQuarticData.holo2 pair_query0188 pair_query0188
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 2 57 57
        0 0 2 57 67
        1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0
        ordered_query0136 ordered_query3876
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 57 2 57
        152 2 1 1 28
        1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2
        ordered_query0191 ordered_query0191
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 2 57 2
        152 2 10 10 28
        1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2
        ordered_query3821 ordered_query3821
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0290 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 57 2 2
        0 0 57 2 67
        1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0
        ordered_query3876 ordered_query0136
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3821 (by decide +kernel))
  · exact scalar030_07

theorem coefficient_0188_0253 :
    rowColumnCheck integerGrams directData pair0188 253 = true := by
  apply row_decoded_column integerGrams directData pair0188 pair0253
    253 pair_query0253.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0188 pair0253
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0188 pair0253
      2 57 3 58 0
      0 0 0 0
      pair_query0188.permutations pair_query0253.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0188 pair0253
        188 253 152 2 1 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0188 pair_query0253
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 3 58 57
        8 1 20 19 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0137 ordered_query3943
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0819 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 58 3 57
        144 2 8 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0192 ordered_query0258
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 3 58 2
        144 2 10 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3822 ordered_query3888
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 58 3 2
        8 1 9 30 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3877 ordered_query0203
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0390 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0188_0442 :
    rowColumnCheck integerGrams directData pair0188 442 = true := by
  apply row_decoded_column integerGrams directData pair0188 pair0442
    442 pair_query0442.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0188 pair0442
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0188 pair0442
      2 57 6 61 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0188.permutations pair_query0442.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0188 pair0442
        188 442 152 2 1 2 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0188 pair_query0442
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 6 61 57
        4 1 2 19 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0140 ordered_query4144
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 61 6 57
        156 3 0 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0195 ordered_query0459
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 6 61 2
        156 3 7 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3825 ordered_query4089
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 61 6 2
        4 1 9 12 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3880 ordered_query0404
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0372 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0188_0677 :
    rowColumnCheck integerGrams directData pair0188 677 = true := by
  apply row_decoded_column integerGrams directData pair0188 pair0677
    677 pair_query0677.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0188 pair0677
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0188 pair0677
      2 57 10 62 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0188.permutations pair_query0677.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0188 pair0677
        188 677 152 2 1 3 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0188 pair_query0677
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 10 62 57
        68 1 2 19 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0144 ordered_query4211
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 62 10 57
        220 3 0 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0196 ordered_query0727
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 10 62 2
        220 3 7 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3829 ordered_query4156
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 62 10 2
        68 1 9 12 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3881 ordered_query0672
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0372 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0188_0896 :
    rowColumnCheck integerGrams directData pair0188 896 = true := by
  apply row_decoded_column integerGrams directData pair0188 pair0896
    896 pair_query0896.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0188 pair0896
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0188 pair0896
      2 57 14 63 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0188.permutations pair_query0896.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0188 pair0896
        188 896 152 2 1 4 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0188 pair_query0896
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 14 63 57
        64 1 2 19 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0148 ordered_query4278
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 63 14 57
        216 3 0 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0197 ordered_query0995
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 14 63 2
        216 3 7 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3833 ordered_query4223
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 63 14 2
        64 1 9 12 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3882 ordered_query0940
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0372 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0188_1099 :
    rowColumnCheck integerGrams directData pair0188 1099 = true := by
  apply row_decoded_column integerGrams directData pair0188 pair1099
    1099 pair_query1099.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0188 pair1099
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0188 pair1099
      2 57 18 64 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0188.permutations pair_query1099.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0188 pair1099
        188 1099 152 2 1 5 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0188 pair_query1099
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 18 64 57
        2 1 2 19 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0152 ordered_query4345
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 64 18 57
        154 3 0 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0198 ordered_query1263
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 18 64 2
        154 3 7 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3837 ordered_query4290
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 64 18 2
        2 1 9 12 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3883 ordered_query1208
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0372 (by decide +kernel))
  · exact scalar063_03

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0188_1415 :
    rowColumnCheck integerGrams directData pair0188 1415 = true := by
  apply row_decoded_column integerGrams directData pair0188 pair1415
    1415 pair_query1415.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0188 pair1415
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0188 pair1415
      2 57 25 65 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0188.permutations pair_query1415.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0188 pair1415
        188 1415 152 2 1 6 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0188 pair_query1415
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 25 65 57
        34 1 2 19 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0159 ordered_query4412
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 65 25 57
        186 3 0 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0199 ordered_query1732
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 25 65 2
        186 3 7 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3844 ordered_query4357
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 65 25 2
        34 1 9 12 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3884 ordered_query1677
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0372 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0188_1682 :
    rowColumnCheck integerGrams directData pair0188 1682 = true := by
  apply row_decoded_column integerGrams directData pair0188 pair1682
    1682 pair_query1682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0188 pair1682
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0188 pair1682
      2 57 32 66 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0188.permutations pair_query1682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0188 pair1682
        188 1682 152 2 1 7 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0188 pair_query1682
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 32 66 57
        32 1 2 19 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0166 ordered_query4479
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 66 32 57
        184 3 0 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0200 ordered_query2201
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 32 66 2
        184 3 7 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3851 ordered_query4424
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 66 32 2
        32 1 9 12 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3885 ordered_query2146
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0372 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0188_1825 :
    rowColumnCheck integerGrams directData pair0188 1825 = true := by
  apply row_decoded_column integerGrams directData pair0188 pair1825
    1825 pair_query1825.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0188 pair1825
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0188 pair1825
      2 57 37 49 0
      0 0 0 0
      pair_query0188.permutations pair_query1825.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0188 pair1825
        188 1825 152 2 1 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0188 pair_query1825
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 37 49 57
        137 2 1 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0171 ordered_query3340
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 49 37 57
        17 1 2 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0183 ordered_query2536
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 37 49 2
        17 1 30 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3856 ordered_query3285
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 49 37 2
        137 2 24 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3868 ordered_query2481
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0682 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0188_1855 :
    rowColumnCheck integerGrams directData pair0188 1855 = true := by
  apply row_decoded_column integerGrams directData pair0188 pair1855
    1855 pair_query1855.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0188 pair1855
    23865452385123749400000000000 0 (-4)
    ((-48757056057902854962638029692) + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0188 pair1855
      2 57 38 50 (-48757056057902854962638029692)
      36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423
      pair_query0188.permutations pair_query1855.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0188 pair1855
        188 1855 152 2 1 13 14
        1 1 (-48757056057902854962638029692) (-48757056057902854962638029692)
        _ _ IntegerQuarticData.holo2 pair_query0188 pair_query1855
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 38 50 57
        129 2 8 21 28
        (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0172 ordered_query3407
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 50 38 57
        25 2 8 21 28
        1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0184 ordered_query2603
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 38 50 2
        25 2 24 19 28
        (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query3857 ordered_query3352
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0691 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 50 38 2
        129 2 24 19 28
        1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query3869 ordered_query2548
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0691 (by decide +kernel))
  · exact scalar056_00

theorem coefficient_0188_1880 :
    rowColumnCheck integerGrams directData pair0188 1880 = true := by
  apply row_decoded_column integerGrams directData pair0188 pair1880
    1880 pair_query1880.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0188 pair1880
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0188 pair1880
      2 57 39 47 0
      0 0 0 0
      pair_query0188.permutations pair_query1880.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0188 pair1880
        188 1880 152 2 1 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0188 pair_query1880
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 39 47 57
        1 1 2 20 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0173 ordered_query3206
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 47 39 57
        153 2 1 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0181 ordered_query2670
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 39 47 2
        153 2 24 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3858 ordered_query3151
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0682 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 47 39 2
        1 1 30 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3866 ordered_query2615
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1212 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0188_1908 :
    rowColumnCheck integerGrams directData pair0188 1908 = true := by
  apply row_decoded_column integerGrams directData pair0188 pair1908
    1908 pair_query1908.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0188 pair1908
    23865452385123749400000000000 0 4
    (48757056057902854962638029692 + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0188 pair1908
      2 57 40 48 48757056057902854962638029692
      (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423)
      pair_query0188.permutations pair_query1908.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0188 pair1908
        188 1908 152 2 1 12 14
        1 1 48757056057902854962638029692 48757056057902854962638029692
        _ _ IntegerQuarticData.holo2 pair_query0188 pair_query1908
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 40 48 57
        9 2 8 21 28
        1 1 (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0174 ordered_query3273
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 48 40 57
        145 2 8 21 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0182 ordered_query2737
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 40 48 2
        145 2 24 19 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query3859 ordered_query3218
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0691 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 48 40 2
        9 2 24 19 28
        1 1 (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query3867 ordered_query2682
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0691 (by decide +kernel))
  · exact scalar056_12

theorem coefficient_0189_0060 :
    rowColumnCheck integerGrams directData pair0189 60 = true := by
  apply row_decoded_column integerGrams directData pair0189 pair0060
    60 pair_query0060.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0189 pair0060
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0189 pair0060
      2 58 0 60 0
      0 0 0 0
      pair_query0189.permutations pair_query0060.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0189 pair0060
        189 60 144 2 8 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0189 pair_query0060
        holo_map144 holo_dim2 holo_nums2
        entry_holo2_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 0 60 58
        136 1 10 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0134 ordered_query4078
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0439 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 60 0 58
        24 2 8 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0194 ordered_query0058
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 0 60 2
        24 2 17 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3886 ordered_query4022
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0495 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 60 0 2
        136 1 29 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3946 ordered_query0002
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1160 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0189_0125 :
    rowColumnCheck integerGrams directData pair0189 125 = true := by
  apply row_decoded_column integerGrams directData pair0189 pair0125
    125 pair_query0125.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0189 pair0125
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0189 pair0125
      2 58 1 59 (-184442809528552495319483134050)
      (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325)
      pair_query0189.permutations pair_query0125.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0189 pair0125
        189 125 144 2 8 9 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0189 pair_query0125
        holo_map144 holo_dim2 holo_nums2
        entry_holo2_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 1 59 58
        128 1 20 29 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0135 ordered_query4011
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0829 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 59 1 58
        16 1 2 1 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0193 ordered_query0125
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 1 59 2
        16 1 11 12 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query3887 ordered_query3955
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0452 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 59 1 2
        128 1 39 30 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query3945 ordered_query0069
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1590 (by decide +kernel))
  · exact scalar030_02

theorem coefficient_0189_0189 :
    rowColumnCheck integerGrams directData pair0189 189 = true := by
  apply row_decoded_column integerGrams directData pair0189 pair0189
    189 pair_query0189.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0189 pair0189
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0189 pair0189
      2 58 2 58 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0189.permutations pair_query0189.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0189 pair0189
        189 189 144 2 8 8 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0189 pair_query0189
        holo_map144 holo_dim2 holo_nums2
        entry_holo2_0120 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 2 58 58
        0 0 2 58 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0136 ordered_query3944
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 58 2 58
        144 2 8 8 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0192 ordered_query0192
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 2 58 2
        144 2 19 19 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query3888 ordered_query3888
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0551 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 58 2 2
        0 0 58 2 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query3944 ordered_query0136
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3888 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_0189_0252 :
    rowColumnCheck integerGrams directData pair0189 252 = true := by
  apply row_decoded_column integerGrams directData pair0189 pair0252
    252 pair_query0252.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0189 pair0252
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0189 pair0252
      2 58 3 57 0
      0 0 0 0
      pair_query0189.permutations pair_query0252.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0189 pair0252
        189 252 144 2 8 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0189 pair_query0252
        holo_map144 holo_dim2 holo_nums2
        entry_holo2_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 3 57 58
        8 1 20 9 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0137 ordered_query3877
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0809 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 57 3 58
        152 2 1 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0191 ordered_query0259
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 3 57 2
        152 2 18 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3889 ordered_query3821
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0514 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 57 3 2
        8 1 19 30 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3943 ordered_query0203
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0790 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0189_0502 :
    rowColumnCheck integerGrams directData pair0189 502 = true := by
  apply row_decoded_column integerGrams directData pair0189 pair0502
    502 pair_query0502.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0189 pair0502
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0189 pair0502
      2 58 7 61 0
      0 0 0 0
      pair_query0189.permutations pair_query0502.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0189 pair0502
        189 502 144 2 8 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0189 pair_query0502
        holo_map144 holo_dim2 holo_nums2
        entry_holo2_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 7 61 58
        12 2 8 16 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0141 ordered_query4145
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 61 7 58
        156 3 0 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0195 ordered_query0527
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 7 61 2
        156 3 9 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3893 ordered_query4089
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 61 7 2
        12 2 7 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3947 ordered_query0471
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0215 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0189_0733 :
    rowColumnCheck integerGrams directData pair0189 733 = true := by
  apply row_decoded_column integerGrams directData pair0189 pair0733
    733 pair_query0733.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0189 pair0733
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0189 pair0733
      2 58 11 62 0
      0 0 0 0
      pair_query0189.permutations pair_query0733.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0189 pair0733
        189 733 144 2 8 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0189 pair_query0733
        holo_map144 holo_dim2 holo_nums2
        entry_holo2_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 11 62 58
        76 2 8 16 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0145 ordered_query4212
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 62 11 58
        220 3 0 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0196 ordered_query0795
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 11 62 2
        220 3 9 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3897 ordered_query4156
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 62 11 2
        76 2 7 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3948 ordered_query0739
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0215 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0189_0948 :
    rowColumnCheck integerGrams directData pair0189 948 = true := by
  apply row_decoded_column integerGrams directData pair0189 pair0948
    948 pair_query0948.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0189 pair0948
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0189 pair0948
      2 58 15 63 0
      0 0 0 0
      pair_query0189.permutations pair_query0948.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0189 pair0948
        189 948 144 2 8 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0189 pair_query0948
        holo_map144 holo_dim2 holo_nums2
        entry_holo2_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 15 63 58
        72 2 8 16 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0149 ordered_query4279
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 63 15 58
        216 3 0 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0197 ordered_query1063
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 15 63 2
        216 3 9 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3901 ordered_query4223
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 63 15 2
        72 2 7 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3949 ordered_query1007
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0215 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0189_1147 :
    rowColumnCheck integerGrams directData pair0189 1147 = true := by
  apply row_decoded_column integerGrams directData pair0189 pair1147
    1147 pair_query1147.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0189 pair1147
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0189 pair1147
      2 58 19 64 0
      0 0 0 0
      pair_query0189.permutations pair_query1147.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0189 pair1147
        189 1147 144 2 8 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0189 pair_query1147
        holo_map144 holo_dim2 holo_nums2
        entry_holo2_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 19 64 58
        10 2 8 16 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0153 ordered_query4346
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 64 19 58
        154 3 0 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0198 ordered_query1331
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 19 64 2
        154 3 9 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3905 ordered_query4290
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 64 19 2
        10 2 7 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3950 ordered_query1275
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0215 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0189_1456 :
    rowColumnCheck integerGrams directData pair0189 1456 = true := by
  apply row_decoded_column integerGrams directData pair0189 pair1456
    1456 pair_query1456.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0189 pair1456
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0189 pair1456
      2 58 26 65 0
      0 0 0 0
      pair_query0189.permutations pair_query1456.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0189 pair1456
        189 1456 144 2 8 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0189 pair_query1456
        holo_map144 holo_dim2 holo_nums2
        entry_holo2_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 26 65 58
        42 2 8 16 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0160 ordered_query4413
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 65 26 58
        186 3 0 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0199 ordered_query1800
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 26 65 2
        186 3 9 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3912 ordered_query4357
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 65 26 2
        42 2 7 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3951 ordered_query1744
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0215 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0189_1716 :
    rowColumnCheck integerGrams directData pair0189 1716 = true := by
  apply row_decoded_column integerGrams directData pair0189 pair1716
    1716 pair_query1716.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0189 pair1716
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0189 pair1716
      2 58 33 66 0
      0 0 0 0
      pair_query0189.permutations pair_query1716.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0189 pair1716
        189 1716 144 2 8 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0189 pair_query1716
        holo_map144 holo_dim2 holo_nums2
        entry_holo2_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 33 66 58
        40 2 8 16 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0167 ordered_query4480
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 66 33 58
        184 3 0 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0200 ordered_query2269
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 33 66 2
        184 3 9 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3919 ordered_query4424
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 66 33 2
        40 2 7 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3952 ordered_query2213
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0215 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0189_1826 :
    rowColumnCheck integerGrams directData pair0189 1826 = true := by
  apply row_decoded_column integerGrams directData pair0189 pair1826
    1826 pair_query1826.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0189 pair1826
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0189 pair1826
      2 58 37 50 181455657647865285794310501300
      (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730)
      pair_query0189.permutations pair_query1826.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0189 pair1826
        189 1826 144 2 8 11 14
        (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0189 pair_query1826
        holo_map144 holo_dim2 holo_nums2
        entry_holo2_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 37 50 58
        137 2 1 23 28
        1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0171 ordered_query3408
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 50 37 58
        25 2 8 20 28
        1 (-1) 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query0184 ordered_query2537
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 37 50 2
        25 2 25 19 28
        (-1) 1 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query3923 ordered_query3352
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0719 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 50 37 2
        137 2 26 10 28
        (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query3936 ordered_query2481
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0738 (by decide +kernel))
  · exact scalar047_00

theorem coefficient_0189_1854 :
    rowColumnCheck integerGrams directData pair0189 1854 = true := by
  apply row_decoded_column integerGrams directData pair0189 pair1854
    1854 pair_query1854.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0189 pair1854
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0189 pair1854
      2 58 38 49 0
      0 0 0 0
      pair_query0189.permutations pair_query1854.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0189 pair1854
        189 1854 144 2 8 12 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0189 pair_query1854
        holo_map144 holo_dim2 holo_nums2
        entry_holo2_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 38 49 58
        129 2 8 22 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0172 ordered_query3341
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 49 38 58
        17 1 2 21 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0183 ordered_query2604
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0101 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 38 49 2
        17 1 31 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3924 ordered_query3285
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1252 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 49 38 2
        129 2 27 19 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3935 ordered_query2548
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0775 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0189_1881 :
    rowColumnCheck integerGrams directData pair0189 1881 = true := by
  apply row_decoded_column integerGrams directData pair0189 pair1881
    1881 pair_query1881.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0189 pair1881
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0189 pair1881
      2 58 39 48 0
      0 0 0 0
      pair_query0189.permutations pair_query1881.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0189 pair1881
        189 1881 144 2 8 13 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0189 pair_query1881
        holo_map144 holo_dim2 holo_nums2
        entry_holo2_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 39 48 58
        1 1 2 21 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0173 ordered_query3274
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0101 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 48 39 58
        145 2 8 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0182 ordered_query2671
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 39 48 2
        145 2 27 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3925 ordered_query3218
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0775 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 48 39 2
        1 1 31 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3934 ordered_query2615
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1252 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0189_1907 :
    rowColumnCheck integerGrams directData pair0189 1907 = true := by
  apply row_decoded_column integerGrams directData pair0189 pair1907
    1907 pair_query1907.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0189 pair1907
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0189 pair1907
      2 58 40 47 (-181455657647865285794310501300)
      34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675
      pair_query0189.permutations pair_query1907.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0189 pair1907
        189 1907 144 2 8 10 14
        (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0189 pair_query1907
        holo_map144 holo_dim2 holo_nums2
        entry_holo2_0122 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 40 47 58
        9 2 8 20 28
        1 1 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query0174 ordered_query3207
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 47 40 58
        153 2 1 23 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0181 ordered_query2738
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 40 47 2
        153 2 26 10 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query3926 ordered_query3151
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0738 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 47 40 2
        9 2 25 19 28
        1 1 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query3933 ordered_query2682
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0719 (by decide +kernel))
  · exact scalar030_01

theorem coefficient_0190_0057 :
    rowColumnCheck integerGrams directData pair0190 57 = true := by
  apply row_decoded_column integerGrams directData pair0190 pair0057
    57 pair_query0057.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0190 pair0057
    23865452385123749400000000000 0 4
    ((-4375064988034342296894599400) + ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0190 pair0057
      2 59 0 57 (-4375064988034342296894599400)
      (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670)
      pair_query0190.permutations pair_query0057.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0190 pair0057
        190 57 16 1 2 0 20
        1 1 (-4375064988034342296894599400) (-4375064988034342296894599400)
        _ _ IntegerQuarticData.holo1 pair_query0190 pair_query0057
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 0 57 59
        136 1 10 9 40
        1 1 (-35964312992178502628690843850) (-35964312992178502628690843850) IntegerQuarticData.mixed1
        ordered_query0134 ordered_query3878
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0409 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 57 0 59
        152 2 1 0 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query0191 ordered_query0059
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 0 57 2
        152 2 17 10 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query3953 ordered_query3821
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0486 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 57 0 2
        136 1 19 0 40
        1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1
        ordered_query4010 ordered_query0002
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0760 (by decide +kernel))
  · exact scalar057_05

theorem coefficient_0190_0124 :
    rowColumnCheck integerGrams directData pair0190 124 = true := by
  apply row_decoded_column integerGrams directData pair0190 pair0124
    124 pair_query0124.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0190 pair0124
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0190 pair0124
      2 59 1 58 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0190.permutations pair_query0124.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0190 pair0124
        190 124 16 1 2 1 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0190 pair_query0124
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 1 58 59
        128 1 20 39 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0135 ordered_query3945
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0839 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 58 1 59
        144 2 8 9 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query0192 ordered_query0126
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 1 58 2
        144 2 18 19 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query3954 ordered_query3888
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0523 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 58 1 2
        128 1 29 30 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query4011 ordered_query0069
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1190 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0190_0190 :
    rowColumnCheck integerGrams directData pair0190 190 = true := by
  apply row_decoded_column integerGrams directData pair0190 pair0190
    190 pair_query0190.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0190 pair0190
    23865452385123749400000000000 16 4
    (216693743492077617554804555540 + ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0190 pair0190
      2 59 2 59 216693743492077617554804555540
      (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520)
      pair_query0190.permutations pair_query0190.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0190 pair0190
        190 190 16 1 2 2 20
        1 1 216693743492077617554804555540 216693743492077617554804555540
        _ _ IntegerQuarticData.holo1 pair_query0190 pair_query0190
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 2 59 59
        0 0 2 59 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query0136 ordered_query4012
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 59 2 59
        16 1 2 2 40
        1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1
        ordered_query0193 ordered_query0193
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 2 59 2
        16 1 12 12 40
        1 1 61196694236783576917137692000 61196694236783576917137692000 IntegerQuarticData.mixed1
        ordered_query3955 ordered_query3955
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0492 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 59 2 2
        0 0 59 2 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query4012 ordered_query0136
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3955 (by decide +kernel))
  · exact scalar057_06

theorem coefficient_0190_0255 :
    rowColumnCheck integerGrams directData pair0190 255 = true := by
  apply row_decoded_column integerGrams directData pair0190 pair0255
    255 pair_query0255.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0190 pair0255
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0190 pair0255
      2 59 3 60 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0190.permutations pair_query0255.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0190 pair0255
        190 255 16 1 2 3 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0190 pair_query0255
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 3 60 59
        8 1 20 39 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0137 ordered_query4079
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0839 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 60 3 59
        24 2 8 9 28
        1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query0194 ordered_query0260
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 3 60 2
        24 2 18 19 28
        1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query3956 ordered_query4022
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0523 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 60 3 2
        8 1 29 30 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query4013 ordered_query0203
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1190 (by decide +kernel))
  · exact scalar057_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0190_0319 :
    rowColumnCheck integerGrams directData pair0190 319 = true := by
  apply row_decoded_column integerGrams directData pair0190 pair0319
    319 pair_query0319.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0190 pair0319
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0190 pair0319
      2 59 4 61 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0190.permutations pair_query0319.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0190 pair0319
        190 319 16 1 2 4 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0190 pair_query0319
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 4 61 59
        140 2 1 16 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0138 ordered_query4146
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 61 4 59
        156 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0195 ordered_query0327
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 4 61 2
        156 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3957 ordered_query4089
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 61 4 2
        140 2 7 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query4014 ordered_query0270
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0206 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0190_0562 :
    rowColumnCheck integerGrams directData pair0190 562 = true := by
  apply row_decoded_column integerGrams directData pair0190 pair0562
    562 pair_query0562.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0190 pair0562
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0190 pair0562
      2 59 8 62 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0190.permutations pair_query0562.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0190 pair0562
        190 562 16 1 2 5 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0190 pair_query0562
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 8 62 59
        204 2 1 16 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0142 ordered_query4213
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 62 8 59
        220 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0196 ordered_query0595
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 8 62 2
        220 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3961 ordered_query4156
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 62 8 2
        204 2 7 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query4015 ordered_query0538
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0206 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0190_0789 :
    rowColumnCheck integerGrams directData pair0190 789 = true := by
  apply row_decoded_column integerGrams directData pair0190 pair0789
    789 pair_query0789.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0190 pair0789
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0190 pair0789
      2 59 12 63 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0190.permutations pair_query0789.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0190 pair0789
        190 789 16 1 2 6 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0190 pair_query0789
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 12 63 59
        200 2 1 16 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0146 ordered_query4280
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 63 12 59
        216 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0197 ordered_query0863
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 12 63 2
        216 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3965 ordered_query4223
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 63 12 2
        200 2 7 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query4016 ordered_query0806
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0206 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0190_1000 :
    rowColumnCheck integerGrams directData pair0190 1000 = true := by
  apply row_decoded_column integerGrams directData pair0190 pair1000
    1000 pair_query1000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0190 pair1000
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0190 pair1000
      2 59 16 64 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0190.permutations pair_query1000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0190 pair1000
        190 1000 16 1 2 7 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0190 pair_query1000
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 16 64 59
        138 2 1 16 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0150 ordered_query4347
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 64 16 59
        154 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0198 ordered_query1131
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 16 64 2
        154 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3969 ordered_query4290
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 64 16 2
        138 2 7 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query4017 ordered_query1074
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0206 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0190_1330 :
    rowColumnCheck integerGrams directData pair0190 1330 = true := by
  apply row_decoded_column integerGrams directData pair0190 pair1330
    1330 pair_query1330.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0190 pair1330
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0190 pair1330
      2 59 23 65 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0190.permutations pair_query1330.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0190 pair1330
        190 1330 16 1 2 8 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0190 pair_query1330
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 23 65 59
        170 2 1 16 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0157 ordered_query4414
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 65 23 59
        186 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0199 ordered_query1600
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 23 65 2
        186 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3976 ordered_query4357
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 65 23 2
        170 2 7 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query4018 ordered_query1543
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0206 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0190_1611 :
    rowColumnCheck integerGrams directData pair0190 1611 = true := by
  apply row_decoded_column integerGrams directData pair0190 pair1611
    1611 pair_query1611.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0190 pair1611
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0190 pair1611
      2 59 30 66 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0190.permutations pair_query1611.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0190 pair1611
        190 1611 16 1 2 9 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0190 pair_query1611
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 30 66 59
        168 2 1 16 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0164 ordered_query4481
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 66 30 59
        184 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0200 ordered_query2069
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 30 66 2
        184 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3983 ordered_query4424
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 66 30 2
        168 2 7 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query4019 ordered_query2012
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0206 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0190_1823 :
    rowColumnCheck integerGrams directData pair0190 1823 = true := by
  apply row_decoded_column integerGrams directData pair0190 pair1823
    1823 pair_query1823.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0190 pair1823
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0190 pair1823
      2 59 37 47 0
      0 0 0 0
      pair_query0190.permutations pair_query1823.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0190 pair1823
        190 1823 16 1 2 10 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0190 pair_query1823
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 37 47 59
        137 2 1 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0171 ordered_query3208
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 47 37 59
        153 2 1 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0181 ordered_query2538
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 37 47 2
        153 2 25 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3990 ordered_query3151
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0710 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 47 37 2
        137 2 25 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4000 ordered_query2481
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0710 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0190_1853 :
    rowColumnCheck integerGrams directData pair0190 1853 = true := by
  apply row_decoded_column integerGrams directData pair0190 pair1853
    1853 pair_query1853.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0190 pair1853
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0190 pair1853
      2 59 38 48 0
      0 0 0 0
      pair_query0190.permutations pair_query1853.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0190 pair1853
        190 1853 16 1 2 11 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0190 pair_query1853
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 38 48 59
        129 2 8 23 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0172 ordered_query3275
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 48 38 59
        145 2 8 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0182 ordered_query2605
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 38 48 2
        145 2 26 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3991 ordered_query3218
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0747 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 48 38 2
        129 2 26 19 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4001 ordered_query2548
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0747 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0190_1882 :
    rowColumnCheck integerGrams directData pair0190 1882 = true := by
  apply row_decoded_column integerGrams directData pair0190 pair1882
    1882 pair_query1882.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0190 pair1882
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0190 pair1882
      2 59 39 49 0
      0 0 0 0
      pair_query0190.permutations pair_query1882.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0190 pair1882
        190 1882 16 1 2 12 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0190 pair_query1882
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 39 49 59
        1 1 2 22 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0173 ordered_query3342
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 49 39 59
        17 1 2 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0183 ordered_query2672
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 39 49 2
        17 1 32 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3992 ordered_query3285
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1292 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 49 39 2
        1 1 32 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4002 ordered_query2615
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1292 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0190_1910 :
    rowColumnCheck integerGrams directData pair0190 1910 = true := by
  apply row_decoded_column integerGrams directData pair0190 pair1910
    1910 pair_query1910.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0190 pair1910
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0190 pair1910
      2 59 40 50 0
      0 0 0 0
      pair_query0190.permutations pair_query1910.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0190 pair1910
        190 1910 16 1 2 13 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0190 pair_query1910
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 40 50 59
        9 2 8 23 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0174 ordered_query3409
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 50 40 59
        25 2 8 23 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0184 ordered_query2739
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 40 50 2
        25 2 26 19 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3993 ordered_query3352
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0747 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 50 40 2
        9 2 26 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4003 ordered_query2682
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0747 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0190_1937 :
    rowColumnCheck integerGrams directData pair0190 1937 = true := by
  apply row_decoded_column integerGrams directData pair0190 pair1937
    1937 pair_query1937.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0190 pair1937
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0190 pair1937
      2 59 41 51 0
      0 0 0 0
      pair_query0190.permutations pair_query1937.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0190 pair1937
        190 1937 16 1 2 14 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0190 pair_query1937
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 41 51 59
        141 3 0 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0175 ordered_query3476
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 51 41 59
        157 3 0 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0185 ordered_query2806
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 41 51 2
        157 3 16 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3994 ordered_query3419
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 51 41 2
        141 3 16 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4004 ordered_query2749
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0190_1963 :
    rowColumnCheck integerGrams directData pair0190 1963 = true := by
  apply row_decoded_column integerGrams directData pair0190 pair1963
    1963 pair_query1963.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0190 pair1963
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0190 pair1963
      2 59 42 52 0
      0 0 0 0
      pair_query0190.permutations pair_query1963.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0190 pair1963
        190 1963 16 1 2 15 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0190 pair_query1963
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 42 52 59
        205 3 0 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0176 ordered_query3543
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 52 42 59
        221 3 0 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0186 ordered_query2873
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 42 52 2
        221 3 16 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3995 ordered_query3486
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 52 42 2
        205 3 16 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4005 ordered_query2816
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0190_1988 :
    rowColumnCheck integerGrams directData pair0190 1988 = true := by
  apply row_decoded_column integerGrams directData pair0190 pair1988
    1988 pair_query1988.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0190 pair1988
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0190 pair1988
      2 59 43 53 0
      0 0 0 0
      pair_query0190.permutations pair_query1988.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0190 pair1988
        190 1988 16 1 2 16 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0190 pair_query1988
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 43 53 59
        201 3 0 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0177 ordered_query3610
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 53 43 59
        217 3 0 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0187 ordered_query2940
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 43 53 2
        217 3 16 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3996 ordered_query3553
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 53 43 2
        201 3 16 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4006 ordered_query2883
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0190_2012 :
    rowColumnCheck integerGrams directData pair0190 2012 = true := by
  apply row_decoded_column integerGrams directData pair0190 pair2012
    2012 pair_query2012.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0190 pair2012
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0190 pair2012
      2 59 44 54 0
      0 0 0 0
      pair_query0190.permutations pair_query2012.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0190 pair2012
        190 2012 16 1 2 17 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0190 pair_query2012
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 44 54 59
        139 3 0 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0178 ordered_query3677
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 54 44 59
        155 3 0 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0188 ordered_query3007
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 44 54 2
        155 3 16 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3997 ordered_query3620
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 54 44 2
        139 3 16 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4007 ordered_query2950
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0190_2035 :
    rowColumnCheck integerGrams directData pair0190 2035 = true := by
  apply row_decoded_column integerGrams directData pair0190 pair2035
    2035 pair_query2035.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0190 pair2035
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0190 pair2035
      2 59 45 55 0
      0 0 0 0
      pair_query0190.permutations pair_query2035.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0190 pair2035
        190 2035 16 1 2 18 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0190 pair_query2035
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 45 55 59
        171 3 0 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0179 ordered_query3744
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 55 45 59
        187 3 0 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0189 ordered_query3074
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 45 55 2
        187 3 16 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3998 ordered_query3687
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 55 45 2
        171 3 16 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4008 ordered_query3017
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0190_2057 :
    rowColumnCheck integerGrams directData pair0190 2057 = true := by
  apply row_decoded_column integerGrams directData pair0190 pair2057
    2057 pair_query2057.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0190 pair2057
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0190 pair2057
      2 59 46 56 0
      0 0 0 0
      pair_query0190.permutations pair_query2057.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0190 pair2057
        190 2057 16 1 2 19 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0190 pair_query2057
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 46 56 59
        169 3 0 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0180 ordered_query3811
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 56 46 59
        185 3 0 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0190 ordered_query3141
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 46 56 2
        185 3 16 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3999 ordered_query3754
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 56 46 2
        169 3 16 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4009 ordered_query3084
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0191_0058 :
    rowColumnCheck integerGrams directData pair0191 58 = true := by
  apply row_decoded_column integerGrams directData pair0191 pair0058
    58 pair_query0058.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0191 pair0058
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0191 pair0058
      2 60 0 58 0
      0 0 0 0
      pair_query0191.permutations pair_query0058.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0191 pair0058
        191 58 24 2 8 0 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0191 pair_query0058
        holo_map024 holo_dim2 holo_nums2
        entry_holo2_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 0 58 60
        136 1 10 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0134 ordered_query3946
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0429 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 58 0 60
        144 2 8 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0192 ordered_query0060
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 0 58 2
        144 2 17 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4020 ordered_query3888
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0495 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 58 0 2
        136 1 39 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4078 ordered_query0002
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1560 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0191_0123 :
    rowColumnCheck integerGrams directData pair0191 123 = true := by
  apply row_decoded_column integerGrams directData pair0191 pair0123
    123 pair_query0123.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0191 pair0123
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0191 pair0123
      2 60 1 57 0
      0 0 0 0
      pair_query0191.permutations pair_query0123.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0191 pair0123
        191 123 24 2 8 1 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0191 pair_query0123
        holo_map024 holo_dim2 holo_nums2
        entry_holo2_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 1 57 60
        128 1 20 9 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0135 ordered_query3879
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0809 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 57 1 60
        152 2 1 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0191 ordered_query0127
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 1 57 2
        152 2 19 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4021 ordered_query3821
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0542 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 57 1 2
        128 1 19 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4077 ordered_query0069
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0790 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0191_0191 :
    rowColumnCheck integerGrams directData pair0191 191 = true := by
  apply row_decoded_column integerGrams directData pair0191 pair0191
    191 pair_query0191.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0191 pair0191
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0191 pair0191
      2 60 2 60 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0191.permutations pair_query0191.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0191 pair0191
        191 191 24 2 8 8 14
        1 1 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0191 pair_query0191
        holo_map024 holo_dim2 holo_nums2
        entry_holo2_0120 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 2 60 60
        0 0 2 60 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0136 ordered_query4080
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 60 2 60
        24 2 8 8 28
        1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0194 ordered_query0194
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 2 60 2
        24 2 19 19 28
        1 1 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query4022 ordered_query4022
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0551 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 60 2 2
        0 0 60 2 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query4080 ordered_query0136
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4022 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_0191_0254 :
    rowColumnCheck integerGrams directData pair0191 254 = true := by
  apply row_decoded_column integerGrams directData pair0191 pair0254
    254 pair_query0254.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0191 pair0254
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0191 pair0254
      2 60 3 59 (-184442809528552495319483134050)
      (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325)
      pair_query0191.permutations pair_query0254.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0191 pair0254
        191 254 24 2 8 9 14
        1 1 (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0191 pair_query0254
        holo_map024 holo_dim2 holo_nums2
        entry_holo2_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 3 59 60
        8 1 20 29 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0137 ordered_query4013
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0829 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 59 3 60
        16 1 2 3 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0193 ordered_query0261
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 3 59 2
        16 1 13 12 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query4023 ordered_query3955
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0532 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 59 3 2
        8 1 39 30 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query4079 ordered_query0203
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1590 (by decide +kernel))
  · exact scalar030_02

theorem coefficient_0191_0381 :
    rowColumnCheck integerGrams directData pair0191 381 = true := by
  apply row_decoded_column integerGrams directData pair0191 pair0381
    381 pair_query0381.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0191 pair0381
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0191 pair0381
      2 60 5 61 0
      0 0 0 0
      pair_query0191.permutations pair_query0381.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0191 pair0381
        191 381 24 2 8 2 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0191 pair_query0381
        holo_map024 holo_dim2 holo_nums2
        entry_holo2_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 5 61 60
        132 2 8 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0139 ordered_query4147
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 61 5 60
        156 3 0 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0195 ordered_query0395
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 5 61 2
        156 3 10 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4025 ordered_query4089
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 61 5 2
        132 2 7 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4081 ordered_query0337
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0215 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0191_0620 :
    rowColumnCheck integerGrams directData pair0191 620 = true := by
  apply row_decoded_column integerGrams directData pair0191 pair0620
    620 pair_query0620.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0191 pair0620
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0191 pair0620
      2 60 9 62 0
      0 0 0 0
      pair_query0191.permutations pair_query0620.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0191 pair0620
        191 620 24 2 8 3 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0191 pair_query0620
        holo_map024 holo_dim2 holo_nums2
        entry_holo2_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 9 62 60
        196 2 8 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0143 ordered_query4214
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 62 9 60
        220 3 0 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0196 ordered_query0663
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 9 62 2
        220 3 10 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4029 ordered_query4156
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 62 9 2
        196 2 7 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4082 ordered_query0605
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0215 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0191_0843 :
    rowColumnCheck integerGrams directData pair0191 843 = true := by
  apply row_decoded_column integerGrams directData pair0191 pair0843
    843 pair_query0843.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0191 pair0843
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0191 pair0843
      2 60 13 63 0
      0 0 0 0
      pair_query0191.permutations pair_query0843.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0191 pair0843
        191 843 24 2 8 4 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0191 pair_query0843
        holo_map024 holo_dim2 holo_nums2
        entry_holo2_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 13 63 60
        192 2 8 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0147 ordered_query4281
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 63 13 60
        216 3 0 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0197 ordered_query0931
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 13 63 2
        216 3 10 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4033 ordered_query4223
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 63 13 2
        192 2 7 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4083 ordered_query0873
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0215 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0191_1050 :
    rowColumnCheck integerGrams directData pair0191 1050 = true := by
  apply row_decoded_column integerGrams directData pair0191 pair1050
    1050 pair_query1050.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0191 pair1050
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0191 pair1050
      2 60 17 64 0
      0 0 0 0
      pair_query0191.permutations pair_query1050.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0191 pair1050
        191 1050 24 2 8 5 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0191 pair_query1050
        holo_map024 holo_dim2 holo_nums2
        entry_holo2_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 17 64 60
        130 2 8 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0151 ordered_query4348
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 64 17 60
        154 3 0 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0198 ordered_query1199
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 17 64 2
        154 3 10 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4037 ordered_query4290
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 64 17 2
        130 2 7 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4084 ordered_query1141
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0215 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0191_1373 :
    rowColumnCheck integerGrams directData pair0191 1373 = true := by
  apply row_decoded_column integerGrams directData pair0191 pair1373
    1373 pair_query1373.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0191 pair1373
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0191 pair1373
      2 60 24 65 0
      0 0 0 0
      pair_query0191.permutations pair_query1373.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0191 pair1373
        191 1373 24 2 8 6 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0191 pair_query1373
        holo_map024 holo_dim2 holo_nums2
        entry_holo2_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 24 65 60
        162 2 8 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0158 ordered_query4415
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 65 24 60
        186 3 0 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0199 ordered_query1668
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 24 65 2
        186 3 10 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4044 ordered_query4357
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 65 24 2
        162 2 7 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4085 ordered_query1610
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0215 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0191_1647 :
    rowColumnCheck integerGrams directData pair0191 1647 = true := by
  apply row_decoded_column integerGrams directData pair0191 pair1647
    1647 pair_query1647.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0191 pair1647
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0191 pair1647
      2 60 31 66 0
      0 0 0 0
      pair_query0191.permutations pair_query1647.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0191 pair1647
        191 1647 24 2 8 7 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0191 pair_query1647
        holo_map024 holo_dim2 holo_nums2
        entry_holo2_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 31 66 60
        160 2 8 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0165 ordered_query4482
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 66 31 60
        184 3 0 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0200 ordered_query2137
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 31 66 2
        184 3 10 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4051 ordered_query4424
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 66 31 2
        160 2 7 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4086 ordered_query2079
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0215 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0191_1824 :
    rowColumnCheck integerGrams directData pair0191 1824 = true := by
  apply row_decoded_column integerGrams directData pair0191 pair1824
    1824 pair_query1824.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0191 pair1824
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0191 pair1824
      2 60 37 48 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query0191.permutations pair_query1824.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0191 pair1824
        191 1824 24 2 8 11 14
        1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0191 pair_query1824
        holo_map024 holo_dim2 holo_nums2
        entry_holo2_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 37 48 60
        137 2 1 22 28
        1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0171 ordered_query3276
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 48 37 60
        145 2 8 20 28
        (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query0182 ordered_query2539
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 37 48 2
        145 2 25 19 28
        (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query4057 ordered_query3218
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0719 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 48 37 2
        137 2 27 10 28
        (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query4068 ordered_query2481
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0766 (by decide +kernel))
  · exact scalar047_01

theorem coefficient_0191_1852 :
    rowColumnCheck integerGrams directData pair0191 1852 = true := by
  apply row_decoded_column integerGrams directData pair0191 pair1852
    1852 pair_query1852.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0191 pair1852
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0191 pair1852
      2 60 38 47 181455657647865285794310501300
      (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675)
      pair_query0191.permutations pair_query1852.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0191 pair1852
        191 1852 24 2 8 10 14
        1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0191 pair_query1852
        holo_map024 holo_dim2 holo_nums2
        entry_holo2_0122 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 38 47 60
        129 2 8 20 28
        (-1) 1 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query0172 ordered_query3209
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 47 38 60
        153 2 1 22 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0181 ordered_query2606
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 38 47 2
        153 2 27 10 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query4058 ordered_query3151
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0766 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 47 38 2
        129 2 25 19 28
        1 (-1) 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query4067 ordered_query2548
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0719 (by decide +kernel))
  · exact scalar030_00

theorem coefficient_0191_1883 :
    rowColumnCheck integerGrams directData pair0191 1883 = true := by
  apply row_decoded_column integerGrams directData pair0191 pair1883
    1883 pair_query1883.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0191 pair1883
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0191 pair1883
      2 60 39 50 0
      0 0 0 0
      pair_query0191.permutations pair_query1883.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0191 pair1883
        191 1883 24 2 8 13 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0191 pair_query1883
        holo_map024 holo_dim2 holo_nums2
        entry_holo2_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 39 50 60
        1 1 2 23 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0173 ordered_query3410
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0103 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 50 39 60
        25 2 8 22 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0184 ordered_query2673
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 39 50 2
        25 2 27 19 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4059 ordered_query3352
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0775 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 50 39 2
        1 1 33 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4070 ordered_query2615
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1332 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0191_1909 :
    rowColumnCheck integerGrams directData pair0191 1909 = true := by
  apply row_decoded_column integerGrams directData pair0191 pair1909
    1909 pair_query1909.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0191 pair1909
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0191 pair1909
      2 60 40 49 0
      0 0 0 0
      pair_query0191.permutations pair_query1909.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0191 pair1909
        191 1909 24 2 8 12 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0191 pair_query1909
        holo_map024 holo_dim2 holo_nums2
        entry_holo2_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 40 49 60
        9 2 8 22 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0174 ordered_query3343
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 49 40 60
        17 1 2 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0183 ordered_query2740
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0103 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 40 49 2
        17 1 33 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4060 ordered_query3285
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1332 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 49 40 2
        9 2 27 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4069 ordered_query2682
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0775 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0192_0192 :
    rowColumnCheck integerGrams directData pair0192 192 = true := by
  apply row_decoded_column integerGrams directData pair0192 pair0192
    192 pair_query0192.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0192 pair0192
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0192 pair0192
      2 61 2 61 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0192.permutations pair_query0192.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0192 pair0192
        192 192 156 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0192 pair_query0192
        holo_map156 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 2 61 61
        0 0 2 61 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0136 ordered_query4148
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 61 2 61
        156 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0195 ordered_query0195
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 2 61 2
        156 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query4089 ordered_query4089
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 61 2 2
        0 0 61 2 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query4148 ordered_query0136
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4089 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0192_0317 :
    rowColumnCheck integerGrams directData pair0192 317 = true := by
  apply row_decoded_column integerGrams directData pair0192 pair0317
    317 pair_query0317.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0192 pair0317
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0192 pair0317
      2 61 4 59 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0192.permutations pair_query0317.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0192 pair0317
        192 317 156 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0192 pair_query0317
        holo_map156 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 4 59 61
        140 2 1 7 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0138 ordered_query4014
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 59 4 61
        16 1 2 4 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0193 ordered_query0329
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 4 59 2
        16 1 14 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4091 ordered_query3955
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0572 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 59 4 2
        140 2 16 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4146 ordered_query0270
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0458 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0192_0380 :
    rowColumnCheck integerGrams directData pair0192 380 = true := by
  apply row_decoded_column integerGrams directData pair0192 pair0380
    380 pair_query0380.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0192 pair0380
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0192 pair0380
      2 61 5 60 0
      0 0 0 0
      pair_query0192.permutations pair_query0380.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0192 pair0380
        192 380 156 3 0 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0192 pair_query0380
        holo_map156 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 5 60 61
        132 2 8 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0139 ordered_query4081
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 60 5 61
        24 2 8 2 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0194 ordered_query0396
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 5 60 2
        24 2 11 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4092 ordered_query4022
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0327 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 60 5 2
        132 2 16 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4147 ordered_query0337
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0467 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0192_0438 :
    rowColumnCheck integerGrams directData pair0192 438 = true := by
  apply row_decoded_column integerGrams directData pair0192 pair0438
    438 pair_query0438.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0192 pair0438
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0192 pair0438
      2 61 6 57 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0192.permutations pair_query0438.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0192 pair0438
        192 438 156 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0192 pair_query0438
        holo_map156 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 6 57 61
        4 1 2 9 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0140 ordered_query3880
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 57 6 61
        152 2 1 2 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0191 ordered_query0463
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 6 57 2
        152 2 11 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4093 ordered_query3821
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 57 6 2
        4 1 19 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4144 ordered_query0404
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0772 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0192_0499 :
    rowColumnCheck integerGrams directData pair0192 499 = true := by
  apply row_decoded_column integerGrams directData pair0192 pair0499
    499 pair_query0499.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0192 pair0499
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0192 pair0499
      2 61 7 58 0
      0 0 0 0
      pair_query0192.permutations pair_query0499.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0192 pair0499
        192 499 156 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0192 pair_query0499
        holo_map156 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 7 58 61
        12 2 8 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0141 ordered_query3947
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 58 7 61
        144 2 8 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0192 ordered_query0530
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 7 58 2
        144 2 11 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4094 ordered_query3888
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0327 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 58 7 2
        12 2 16 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4145 ordered_query0471
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0467 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0192_0678 :
    rowColumnCheck integerGrams directData pair0192 678 = true := by
  apply row_decoded_column integerGrams directData pair0192 pair0678
    678 pair_query0678.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0192 pair0678
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0192 pair0678
      2 61 10 63 0
      0 0 0 0
      pair_query0192.permutations pair_query0678.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0192 pair0678
        192 678 156 3 0 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0192 pair_query0678
        holo_map156 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 10 63 61
        68 1 2 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0144 ordered_query4282
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 63 10 61
        216 3 0 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0197 ordered_query0731
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 10 63 2
        216 3 13 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4097 ordered_query4223
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 63 10 2
        68 1 29 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4150 ordered_query0672
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1172 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0192_0895 :
    rowColumnCheck integerGrams directData pair0192 895 = true := by
  apply row_decoded_column integerGrams directData pair0192 pair0895
    895 pair_query0895.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0192 pair0895
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0192 pair0895
      2 61 14 62 0
      0 0 0 0
      pair_query0192.permutations pair_query0895.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0192 pair0895
        192 895 156 3 0 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0192 pair_query0895
        holo_map156 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 14 62 61
        64 1 2 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0148 ordered_query4215
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 62 14 61
        220 3 0 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0196 ordered_query0999
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 14 62 2
        220 3 12 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4101 ordered_query4156
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 62 14 2
        64 1 39 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4149 ordered_query0940
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1572 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0192_1884 :
    rowColumnCheck integerGrams directData pair0192 1884 = true := by
  apply row_decoded_column integerGrams directData pair0192 pair1884
    1884 pair_query1884.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0192 pair1884
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0192 pair1884
      2 61 39 51 0
      0 0 0 0
      pair_query0192.permutations pair_query1884.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0192 pair1884
        192 1884 156 3 0 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0192 pair_query1884
        holo_map156 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 39 51 61
        1 1 2 24 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0173 ordered_query3478
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 51 39 61
        157 3 0 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0185 ordered_query2674
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 39 51 2
        157 3 17 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4126 ordered_query3419
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 51 39 2
        1 1 34 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4138 ordered_query2615
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1372 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0192_1935 :
    rowColumnCheck integerGrams directData pair0192 1935 = true := by
  apply row_decoded_column integerGrams directData pair0192 pair1935
    1935 pair_query1935.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0192 pair1935
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0192 pair1935
      2 61 41 49 0
      0 0 0 0
      pair_query0192.permutations pair_query1935.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0192 pair1935
        192 1935 156 3 0 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0192 pair_query1935
        holo_map156 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 41 49 61
        141 3 0 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0175 ordered_query3344
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 49 41 61
        17 1 2 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0183 ordered_query2808
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 41 49 2
        17 1 34 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4128 ordered_query3285
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1372 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 49 41 2
        141 3 17 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4136 ordered_query2749
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0193_0193 :
    rowColumnCheck integerGrams directData pair0193 193 = true := by
  apply row_decoded_column integerGrams directData pair0193 pair0193
    193 pair_query0193.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0193 pair0193
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0193 pair0193
      2 62 2 62 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0193.permutations pair_query0193.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0193 pair0193
        193 193 220 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0193 pair_query0193
        holo_map220 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 2 62 62
        0 0 2 62 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0136 ordered_query4216
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0196 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 62 2 62
        220 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0196 ordered_query0196
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 2 62 2
        220 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query4156 ordered_query4156
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 62 2 2
        0 0 62 2 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query4216 ordered_query0136
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4156 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0193_0444 :
    rowColumnCheck integerGrams directData pair0193 444 = true := by
  apply row_decoded_column integerGrams directData pair0193 pair0444
    444 pair_query0444.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0193 pair0444
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0193 pair0444
      2 62 6 63 0
      0 0 0 0
      pair_query0193.permutations pair_query0444.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0193 pair0444
        193 444 220 3 0 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0193 pair_query0444
        holo_map220 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 6 63 62
        4 1 2 39 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0140 ordered_query4283
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 63 6 62
        216 3 0 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0197 ordered_query0464
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 6 63 2
        216 3 12 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4160 ordered_query4223
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 63 6 2
        4 1 29 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4217 ordered_query0404
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1172 (by decide +kernel))
  · exact scalar065_10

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

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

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


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0195_1092 :
    rowColumnCheck integerGrams directData pair0195 1092 = true := by
  apply row_decoded_column integerGrams directData pair0195 pair1092
    1092 pair_query1092.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0195 pair1092
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0195 pair1092
      2 64 18 57 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0195.permutations pair_query1092.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0195 pair1092
        195 1092 154 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0195 pair_query1092
        holo_map154 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 18 57 64
        2 1 2 9 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0152 ordered_query3883
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 57 18 64
        152 2 1 5 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0191 ordered_query1270
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 18 57 2
        152 2 14 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4306 ordered_query3821
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0402 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 57 18 2
        2 1 19 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4345 ordered_query1208
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0772 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0195_1141 :
    rowColumnCheck integerGrams directData pair0195 1141 = true := by
  apply row_decoded_column integerGrams directData pair0195 pair1141
    1141 pair_query1141.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0195 pair1141
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0195 pair1141
      2 64 19 58 0
      0 0 0 0
      pair_query0195.permutations pair_query1141.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0195 pair1141
        195 1141 154 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0195 pair_query1141
        holo_map154 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 19 58 64
        10 2 8 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0153 ordered_query3950
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 58 19 64
        144 2 8 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0192 ordered_query1337
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 19 58 2
        144 2 14 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4307 ordered_query3888
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0411 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 58 19 2
        10 2 16 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4346 ordered_query1275
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0467 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0195_1416 :
    rowColumnCheck integerGrams directData pair0195 1416 = true := by
  apply row_decoded_column integerGrams directData pair0195 pair1416
    1416 pair_query1416.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0195 pair1416
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0195 pair1416
      2 64 25 66 0
      0 0 0 0
      pair_query0195.permutations pair_query1416.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0195 pair1416
        195 1416 154 3 0 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0195 pair_query1416
        holo_map154 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 25 66 64
        34 1 2 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0159 ordered_query4486
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 66 25 64
        184 3 0 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0200 ordered_query1739
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 25 66 2
        184 3 13 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4313 ordered_query4424
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 66 25 2
        34 1 29 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4354 ordered_query1677
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1172 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0195_1681 :
    rowColumnCheck integerGrams directData pair0195 1681 = true := by
  apply row_decoded_column integerGrams directData pair0195 pair1681
    1681 pair_query1681.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0195 pair1681
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0195 pair1681
      2 64 32 65 0
      0 0 0 0
      pair_query0195.permutations pair_query1681.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0195 pair1681
        195 1681 154 3 0 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0195 pair_query1681
        holo_map154 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 32 65 64
        32 1 2 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0166 ordered_query4419
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 65 32 64
        186 3 0 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0199 ordered_query2208
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 32 65 2
        186 3 12 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4320 ordered_query4357
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 65 32 2
        32 1 39 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4353 ordered_query2146
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1572 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0195_1887 :
    rowColumnCheck integerGrams directData pair0195 1887 = true := by
  apply row_decoded_column integerGrams directData pair0195 pair1887
    1887 pair_query1887.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0195 pair1887
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0195 pair1887
      2 64 39 54 0
      0 0 0 0
      pair_query0195.permutations pair_query1887.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0195 pair1887
        195 1887 154 3 0 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0195 pair_query1887
        holo_map154 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 39 54 64
        1 1 2 27 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0173 ordered_query3682
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 54 39 64
        155 3 0 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0188 ordered_query2677
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 39 54 2
        155 3 17 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4327 ordered_query3620
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 54 39 2
        1 1 37 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4342 ordered_query2615
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1492 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0195_2007 :
    rowColumnCheck integerGrams directData pair0195 2007 = true := by
  apply row_decoded_column integerGrams directData pair0195 pair2007
    2007 pair_query2007.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0195 pair2007
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0195 pair2007
      2 64 44 49 0
      0 0 0 0
      pair_query0195.permutations pair_query2007.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0195 pair2007
        195 2007 154 3 0 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0195 pair_query2007
        holo_map154 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 44 49 64
        139 3 0 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0178 ordered_query3347
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 49 44 64
        17 1 2 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0183 ordered_query3012
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 44 49 2
        17 1 37 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4332 ordered_query3285
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1492 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 49 44 2
        139 3 17 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4337 ordered_query2950
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0196_0196 :
    rowColumnCheck integerGrams directData pair0196 196 = true := by
  apply row_decoded_column integerGrams directData pair0196 pair0196
    196 pair_query0196.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0196 pair0196
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0196 pair0196
      2 65 2 65 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0196.permutations pair_query0196.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0196 pair0196
        196 196 186 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0196 pair_query0196
        holo_map186 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 2 65 65
        0 0 2 65 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0136 ordered_query4420
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0199 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 65 2 65
        186 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0199 ordered_query0199
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 2 65 2
        186 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query4357 ordered_query4357
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 65 2 2
        0 0 65 2 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query4420 ordered_query0136
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4357 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0196_1101 :
    rowColumnCheck integerGrams directData pair0196 1101 = true := by
  apply row_decoded_column integerGrams directData pair0196 pair1101
    1101 pair_query1101.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0196 pair1101
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0196 pair1101
      2 65 18 66 0
      0 0 0 0
      pair_query0196.permutations pair_query1101.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0196 pair1101
        196 1101 186 3 0 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0196 pair_query1101
        holo_map186 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 18 66 65
        2 1 2 39 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0152 ordered_query4487
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 66 18 65
        184 3 0 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0200 ordered_query1271
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 18 66 2
        184 3 12 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4373 ordered_query4424
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 66 18 2
        2 1 29 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4421 ordered_query1208
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1172 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0196_1324 :
    rowColumnCheck integerGrams directData pair0196 1324 = true := by
  apply row_decoded_column integerGrams directData pair0196 pair1324
    1324 pair_query1324.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0196 pair1324
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0196 pair1324
      2 65 23 59 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0196.permutations pair_query1324.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0196 pair1324
        196 1324 186 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0196 pair_query1324
        holo_map186 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 23 59 65
        170 2 1 7 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0157 ordered_query4018
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 59 23 65
        16 1 2 8 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0193 ordered_query1606
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 23 59 2
        16 1 18 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4378 ordered_query3955
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0732 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 59 23 2
        170 2 16 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4414 ordered_query1543
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0458 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0196_1368 :
    rowColumnCheck integerGrams directData pair0196 1368 = true := by
  apply row_decoded_column integerGrams directData pair0196 pair1368
    1368 pair_query1368.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0196 pair1368
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0196 pair1368
      2 65 24 60 0
      0 0 0 0
      pair_query0196.permutations pair_query1368.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0196 pair1368
        196 1368 186 3 0 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0196 pair_query1368
        holo_map186 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 24 60 65
        162 2 8 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0158 ordered_query4085
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 60 24 65
        24 2 8 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0194 ordered_query1673
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 24 60 2
        24 2 15 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4379 ordered_query4022
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0439 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 60 24 2
        162 2 16 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4415 ordered_query1610
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0467 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0196_1407 :
    rowColumnCheck integerGrams directData pair0196 1407 = true := by
  apply row_decoded_column integerGrams directData pair0196 pair1407
    1407 pair_query1407.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0196 pair1407
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0196 pair1407
      2 65 25 57 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0196.permutations pair_query1407.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0196 pair1407
        196 1407 186 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0196 pair_query1407
        holo_map186 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 25 57 65
        34 1 2 9 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0159 ordered_query3884
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 57 25 65
        152 2 1 6 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0191 ordered_query1740
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 25 57 2
        152 2 15 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4380 ordered_query3821
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0430 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 57 25 2
        34 1 19 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4412 ordered_query1677
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0772 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0196_1449 :
    rowColumnCheck integerGrams directData pair0196 1449 = true := by
  apply row_decoded_column integerGrams directData pair0196 pair1449
    1449 pair_query1449.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0196 pair1449
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0196 pair1449
      2 65 26 58 0
      0 0 0 0
      pair_query0196.permutations pair_query1449.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0196 pair1449
        196 1449 186 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0196 pair_query1449
        holo_map186 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 26 58 65
        42 2 8 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0160 ordered_query3951
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 58 26 65
        144 2 8 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0192 ordered_query1807
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 26 58 2
        144 2 15 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4381 ordered_query3888
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0439 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 58 26 2
        42 2 16 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4413 ordered_query1744
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0467 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0196_1680 :
    rowColumnCheck integerGrams directData pair0196 1680 = true := by
  apply row_decoded_column integerGrams directData pair0196 pair1680
    1680 pair_query1680.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0196 pair1680
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0196 pair1680
      2 65 32 64 0
      0 0 0 0
      pair_query0196.permutations pair_query1680.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0196 pair1680
        196 1680 186 3 0 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0196 pair_query1680
        holo_map186 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 32 64 65
        32 1 2 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0166 ordered_query4353
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 64 32 65
        154 3 0 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0198 ordered_query2209
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 32 64 2
        154 3 12 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4387 ordered_query4290
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 64 32 2
        32 1 29 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4419 ordered_query2146
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1172 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0196_1888 :
    rowColumnCheck integerGrams directData pair0196 1888 = true := by
  apply row_decoded_column integerGrams directData pair0196 pair1888
    1888 pair_query1888.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0196 pair1888
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0196 pair1888
      2 65 39 55 0
      0 0 0 0
      pair_query0196.permutations pair_query1888.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0196 pair1888
        196 1888 186 3 0 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0196 pair_query1888
        holo_map186 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 39 55 65
        1 1 2 28 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0173 ordered_query3750
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0108 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 55 39 65
        187 3 0 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0189 ordered_query2678
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 39 55 2
        187 3 17 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4394 ordered_query3687
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 55 39 2
        1 1 38 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4410 ordered_query2615
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1532 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0196_2029 :
    rowColumnCheck integerGrams directData pair0196 2029 = true := by
  apply row_decoded_column integerGrams directData pair0196 pair2029
    2029 pair_query2029.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0196 pair2029
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0196 pair2029
      2 65 45 49 0
      0 0 0 0
      pair_query0196.permutations pair_query2029.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0196 pair2029
        196 2029 186 3 0 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0196 pair_query2029
        holo_map186 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 45 49 65
        171 3 0 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0179 ordered_query3348
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 49 45 65
        17 1 2 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0183 ordered_query3080
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0108 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 45 49 2
        17 1 38 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4400 ordered_query3285
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1532 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 49 45 2
        171 3 17 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4404 ordered_query3017
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0197_0197 :
    rowColumnCheck integerGrams directData pair0197 197 = true := by
  apply row_decoded_column integerGrams directData pair0197 pair0197
    197 pair_query0197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0197 pair0197
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0197 pair0197
      2 66 2 66 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0197.permutations pair_query0197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0197 pair0197
        197 197 184 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0197 pair_query0197
        holo_map184 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 2 66 66
        0 0 2 66 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0136 ordered_query4488
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 66 2 66
        184 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0200 ordered_query0200
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 2 66 2
        184 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query4424 ordered_query4424
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 66 2 2
        0 0 66 2 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query4488 ordered_query0136
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4424 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0197_1100 :
    rowColumnCheck integerGrams directData pair0197 1100 = true := by
  apply row_decoded_column integerGrams directData pair0197 pair1100
    1100 pair_query1100.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0197 pair1100
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0197 pair1100
      2 66 18 65 0
      0 0 0 0
      pair_query0197.permutations pair_query1100.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0197 pair1100
        197 1100 184 3 0 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0197 pair_query1100
        holo_map184 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 18 65 66
        2 1 2 29 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0152 ordered_query4421
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 65 18 66
        186 3 0 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0199 ordered_query1272
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 18 65 2
        186 3 13 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4440 ordered_query4357
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 65 18 2
        2 1 39 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4487 ordered_query1208
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1572 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0197_1414 :
    rowColumnCheck integerGrams directData pair0197 1414 = true := by
  apply row_decoded_column integerGrams directData pair0197 pair1414
    1414 pair_query1414.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0197 pair1414
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0197 pair1414
      2 66 25 64 0
      0 0 0 0
      pair_query0197.permutations pair_query1414.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0197 pair1414
        197 1414 184 3 0 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0197 pair_query1414
        holo_map184 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 25 64 66
        34 1 2 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0159 ordered_query4354
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 64 25 66
        154 3 0 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0198 ordered_query1741
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 25 64 2
        154 3 13 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4447 ordered_query4290
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 64 25 2
        34 1 39 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4486 ordered_query1677
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1572 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0197_1604 :
    rowColumnCheck integerGrams directData pair0197 1604 = true := by
  apply row_decoded_column integerGrams directData pair0197 pair1604
    1604 pair_query1604.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0197 pair1604
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0197 pair1604
      2 66 30 59 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0197.permutations pair_query1604.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0197 pair1604
        197 1604 184 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0197 pair_query1604
        holo_map184 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 30 59 66
        168 2 1 7 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0164 ordered_query4019
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 59 30 66
        16 1 2 9 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0193 ordered_query2076
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 30 59 2
        16 1 19 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4452 ordered_query3955
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0772 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 59 30 2
        168 2 16 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4481 ordered_query2012
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0458 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0197_1641 :
    rowColumnCheck integerGrams directData pair0197 1641 = true := by
  apply row_decoded_column integerGrams directData pair0197 pair1641
    1641 pair_query1641.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0197 pair1641
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0197 pair1641
      2 66 31 60 0
      0 0 0 0
      pair_query0197.permutations pair_query1641.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0197 pair1641
        197 1641 184 3 0 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0197 pair_query1641
        holo_map184 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 31 60 66
        160 2 8 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0165 ordered_query4086
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 60 31 66
        24 2 8 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0194 ordered_query2143
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 31 60 2
        24 2 16 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4453 ordered_query4022
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0467 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 60 31 2
        160 2 16 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4482 ordered_query2079
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0467 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0197_1673 :
    rowColumnCheck integerGrams directData pair0197 1673 = true := by
  apply row_decoded_column integerGrams directData pair0197 pair1673
    1673 pair_query1673.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0197 pair1673
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0197 pair1673
      2 66 32 57 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0197.permutations pair_query1673.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0197 pair1673
        197 1673 184 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0197 pair_query1673
        holo_map184 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 32 57 66
        32 1 2 9 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0166 ordered_query3885
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 57 32 66
        152 2 1 7 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0191 ordered_query2210
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 32 57 2
        152 2 16 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4454 ordered_query3821
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0458 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 57 32 2
        32 1 19 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4479 ordered_query2146
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0772 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0197_1708 :
    rowColumnCheck integerGrams directData pair0197 1708 = true := by
  apply row_decoded_column integerGrams directData pair0197 pair1708
    1708 pair_query1708.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0197 pair1708
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0197 pair1708
      2 66 33 58 0
      0 0 0 0
      pair_query0197.permutations pair_query1708.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0197 pair1708
        197 1708 184 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0197 pair_query1708
        holo_map184 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 33 58 66
        40 2 8 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0167 ordered_query3952
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 58 33 66
        144 2 8 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0192 ordered_query2277
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 33 58 2
        144 2 16 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4455 ordered_query3888
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0467 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 58 33 2
        40 2 16 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4480 ordered_query2213
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0467 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0197_1889 :
    rowColumnCheck integerGrams directData pair0197 1889 = true := by
  apply row_decoded_column integerGrams directData pair0197 pair1889
    1889 pair_query1889.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0197 pair1889
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0197 pair1889
      2 66 39 56 0
      0 0 0 0
      pair_query0197.permutations pair_query1889.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0197 pair1889
        197 1889 184 3 0 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0197 pair_query1889
        holo_map184 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 39 56 66
        1 1 2 29 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0173 ordered_query3818
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 56 39 66
        185 3 0 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0190 ordered_query2679
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 39 56 2
        185 3 17 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4461 ordered_query3754
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 56 39 2
        1 1 39 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4478 ordered_query2615
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1572 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0197_2050 :
    rowColumnCheck integerGrams directData pair0197 2050 = true := by
  apply row_decoded_column integerGrams directData pair0197 pair2050
    2050 pair_query2050.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0197 pair2050
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0197 pair2050
      2 66 46 49 0
      0 0 0 0
      pair_query0197.permutations pair_query2050.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0197 pair2050
        197 2050 184 3 0 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0197 pair_query2050
        holo_map184 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 46 49 66
        169 3 0 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0180 ordered_query3349
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 49 46 66
        17 1 2 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0183 ordered_query3148
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 46 49 2
        17 1 39 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4468 ordered_query3285
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1572 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 49 46 2
        169 3 17 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4471 ordered_query3084
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
