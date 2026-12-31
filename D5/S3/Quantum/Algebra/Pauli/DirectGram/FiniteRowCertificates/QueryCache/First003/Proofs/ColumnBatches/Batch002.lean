/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First003/Proofs/ColumnBatches/Batch002
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First003/Proofs/ColumnBatches/Batch002.coefficient_0244_1363
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Entries003Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Entries003Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Ordered003Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Ordered004Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Ordered005Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Ordered006Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Entries007Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Entries007Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Ordered007Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Ordered008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Ordered009Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Entries010Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Ordered010Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Entries011Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Ordered011Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Ordered013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Ordered014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Entries028Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part01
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

theorem coefficient_0244_1363 :
    rowColumnCheck integerGrams directData pair0244 1363 = true := by
  apply row_decoded_column integerGrams directData pair0244 pair1363
    1363 pair_query1363.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0244 pair1363
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0244 pair1363
      3 49 24 55 0
      0 0 0 0
      pair_query0244.permutations pair_query1363.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0244 pair1363
        244 1363 25 2 9 6 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0244 pair_query1363
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 24 55 49
        170 2 9 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0225 ordered_query3734
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0267 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 55 24 49
        179 3 0 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0256 ordered_query1657
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 24 55 3
        179 3 9 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3307 ordered_query3688
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 55 24 3
        170 2 6 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3338 ordered_query1611
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0186 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0244_1637 :
    rowColumnCheck integerGrams directData pair0244 1637 = true := by
  apply row_decoded_column integerGrams directData pair0244 pair1637
    1637 pair_query1637.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0244 pair1637
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0244 pair1637
      3 49 31 56 0
      0 0 0 0
      pair_query0244.permutations pair_query1637.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0244 pair1637
        244 1637 25 2 9 7 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0244 pair_query1637
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 31 56 49
        168 2 9 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0232 ordered_query3801
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0267 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 56 31 49
        177 3 0 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0257 ordered_query2126
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 31 56 3
        177 3 9 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3314 ordered_query3755
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 56 31 3
        168 2 6 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3339 ordered_query2080
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0186 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0244_1834 :
    rowColumnCheck integerGrams directData pair0244 1834 = true := by
  apply row_decoded_column integerGrams directData pair0244 pair1834
    1834 pair_query1834.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0244 pair1834
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0244 pair1834
      3 49 37 58 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query0244.permutations pair_query1834.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0244 pair1834
        244 1834 25 2 9 10 14
        1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0244 pair_query1834
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 37 58 49
        129 2 1 27 28
        1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0238 ordered_query3935
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 58 37 49
        152 2 9 24 28
        (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query0259 ordered_query2528
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0276 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 37 58 3
        152 2 21 18 28
        (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query3320 ordered_query3889
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0606 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 58 37 3
        129 2 22 10 28
        (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query3341 ordered_query2482
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0626 (by decide +kernel))
  · exact scalar047_01

theorem coefficient_0244_1862 :
    rowColumnCheck integerGrams directData pair0244 1862 = true := by
  apply row_decoded_column integerGrams directData pair0244 pair1862
    1862 pair_query1862.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0244 pair1862
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0244 pair1862
      3 49 38 57 181455657647865285794310501300
      (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675)
      pair_query0244.permutations pair_query1862.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0244 pair1862
        244 1862 25 2 9 11 14
        1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0244 pair_query1862
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 38 57 49
        137 2 9 24 28
        (-1) 1 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query0239 ordered_query3868
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0276 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 57 38 49
        144 2 1 27 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0258 ordered_query2595
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 38 57 3
        144 2 22 10 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query3321 ordered_query3822
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0626 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 57 38 3
        137 2 21 18 28
        1 (-1) 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query3340 ordered_query2549
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0606 (by decide +kernel))
  · exact scalar030_00

theorem coefficient_0244_1893 :
    rowColumnCheck integerGrams directData pair0244 1893 = true := by
  apply row_decoded_column integerGrams directData pair0244 pair1893
    1893 pair_query1893.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0244 pair1893
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0244 pair1893
      3 49 39 60 0
      0 0 0 0
      pair_query0244.permutations pair_query1893.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0244 pair1893
        244 1893 25 2 9 12 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0244 pair_query1893
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 39 60 49
        9 2 9 27 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0240 ordered_query4069
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0279 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 60 39 49
        16 1 3 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0261 ordered_query2662
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 39 60 3
        16 1 22 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3322 ordered_query4023
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0893 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 60 39 3
        9 2 22 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3343 ordered_query2616
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0634 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0244_1919 :
    rowColumnCheck integerGrams directData pair0244 1919 = true := by
  apply row_decoded_column integerGrams directData pair0244 pair1919
    1919 pair_query1919.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0244 pair1919
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0244 pair1919
      3 49 40 59 0
      0 0 0 0
      pair_query0244.permutations pair_query1919.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0244 pair1919
        244 1919 25 2 9 13 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0244 pair_query1919
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 40 59 49
        1 1 3 32 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0241 ordered_query4002
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 59 40 49
        24 2 9 27 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0260 ordered_query2729
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0279 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 40 59 3
        24 2 22 18 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3323 ordered_query3956
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0634 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 59 40 3
        1 1 22 13 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3342 ordered_query2683
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0893 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0245_0047 :
    rowColumnCheck integerGrams directData pair0245 47 = true := by
  apply row_decoded_column integerGrams directData pair0245 pair0047
    47 pair_query0047.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0245 pair0047
    23865452385123749400000000000 0 4
    ((-4375064988034342296894599400) + ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0245 pair0047
      3 50 0 47 (-4375064988034342296894599400)
      (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670)
      pair_query0245.permutations pair_query0047.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0245 pair0047
        245 47 17 1 3 0 20
        1 1 (-4375064988034342296894599400) (-4375064988034342296894599400)
        _ _ IntegerQuarticData.holo1 pair_query0245 pair_query0047
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 0 47 50
        128 1 10 8 40
        1 1 (-35964312992178502628690843850) (-35964312992178502628690843850) IntegerQuarticData.mixed1
        ordered_query0201 ordered_query3199
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0408 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 47 0 50
        145 2 1 0 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query0248 ordered_query0050
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 0 47 3
        145 2 17 10 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query3350 ordered_query3152
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0486 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 47 0 3
        128 1 18 0 40
        1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1
        ordered_query3397 ordered_query0003
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0720 (by decide +kernel))
  · exact scalar057_05

theorem coefficient_0245_0114 :
    rowColumnCheck integerGrams directData pair0245 114 = true := by
  apply row_decoded_column integerGrams directData pair0245 pair0114
    114 pair_query0114.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0245 pair0114
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0245 pair0114
      3 50 1 48 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0245.permutations pair_query0114.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0245 pair0114
        245 114 17 1 3 1 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0245 pair_query0114
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 1 48 50
        136 1 30 28 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0202 ordered_query3266
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 48 1 50
        153 2 9 8 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query0249 ordered_query0117
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0260 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 1 48 3
        153 2 19 18 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query3351 ordered_query3219
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0550 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 48 1 3
        136 1 38 20 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query3398 ordered_query0070
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1540 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0245_0180 :
    rowColumnCheck integerGrams directData pair0245 180 = true := by
  apply row_decoded_column integerGrams directData pair0245 pair0180
    180 pair_query0180.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0245 pair0180
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0245 pair0180
      3 50 2 49 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0245.permutations pair_query0180.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0245 pair0180
        245 180 17 1 3 2 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0245 pair_query0180
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 2 49 50
        8 1 30 28 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0203 ordered_query3333
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 49 2 50
        25 2 9 8 28
        1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query0250 ordered_query0184
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0260 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 2 49 3
        25 2 19 18 28
        1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query3352 ordered_query3286
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0550 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 49 2 3
        8 1 38 20 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query3399 ordered_query0137
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1540 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0245_0245 :
    rowColumnCheck integerGrams directData pair0245 245 = true := by
  apply row_decoded_column integerGrams directData pair0245 pair0245
    245 pair_query0245.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0245 pair0245
    23865452385123749400000000000 16 4
    (216693743492077617554804555540 + ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0245 pair0245
      3 50 3 50 216693743492077617554804555540
      (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520)
      pair_query0245.permutations pair_query0245.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0245 pair0245
        245 245 17 1 3 3 20
        1 1 216693743492077617554804555540 216693743492077617554804555540
        _ _ IntegerQuarticData.holo1 pair_query0245 pair_query0245
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 3 50 50
        0 0 3 50 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query0204 ordered_query3400
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 50 3 50
        17 1 3 3 40
        1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1
        ordered_query0251 ordered_query0251
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 3 50 3
        17 1 13 13 40
        1 1 61196694236783576917137692000 61196694236783576917137692000 IntegerQuarticData.mixed1
        ordered_query3353 ordered_query3353
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0533 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 50 3 3
        0 0 50 3 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query3400 ordered_query0204
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3353 (by decide +kernel))
  · exact scalar057_06

theorem coefficient_0245_0309 :
    rowColumnCheck integerGrams directData pair0245 309 = true := by
  apply row_decoded_column integerGrams directData pair0245 pair0309
    309 pair_query0309.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0245 pair0309
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0245 pair0309
      3 50 4 51 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0245.permutations pair_query0309.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0245 pair0309
        245 309 17 1 3 4 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0245 pair_query0309
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 4 51 50
        132 2 1 15 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0205 ordered_query3467
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 51 4 50
        149 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0252 ordered_query0318
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 4 51 3
        149 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3354 ordered_query3420
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 51 4 3
        132 2 6 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3401 ordered_query0271
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0178 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0245_0552 :
    rowColumnCheck integerGrams directData pair0245 552 = true := by
  apply row_decoded_column integerGrams directData pair0245 pair0552
    552 pair_query0552.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0245 pair0552
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0245 pair0552
      3 50 8 52 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0245.permutations pair_query0552.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0245 pair0552
        245 552 17 1 3 5 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0245 pair_query0552
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 8 52 50
        196 2 1 15 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0209 ordered_query3534
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 52 8 50
        213 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0253 ordered_query0586
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 8 52 3
        213 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3358 ordered_query3487
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 52 8 3
        196 2 6 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3402 ordered_query0539
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0178 (by decide +kernel))
  · exact scalar057_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0245_0779 :
    rowColumnCheck integerGrams directData pair0245 779 = true := by
  apply row_decoded_column integerGrams directData pair0245 pair0779
    779 pair_query0779.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0245 pair0779
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0245 pair0779
      3 50 12 53 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0245.permutations pair_query0779.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0245 pair0779
        245 779 17 1 3 6 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0245 pair_query0779
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 12 53 50
        192 2 1 15 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0213 ordered_query3601
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 53 12 50
        209 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0254 ordered_query0854
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 12 53 3
        209 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3362 ordered_query3554
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 53 12 3
        192 2 6 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3403 ordered_query0807
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0178 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0245_0990 :
    rowColumnCheck integerGrams directData pair0245 990 = true := by
  apply row_decoded_column integerGrams directData pair0245 pair0990
    990 pair_query0990.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0245 pair0990
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0245 pair0990
      3 50 16 54 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0245.permutations pair_query0990.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0245 pair0990
        245 990 17 1 3 7 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0245 pair_query0990
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 16 54 50
        130 2 1 15 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0217 ordered_query3668
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 54 16 50
        147 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0255 ordered_query1122
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 16 54 3
        147 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3366 ordered_query3621
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 54 16 3
        130 2 6 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3404 ordered_query1075
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0178 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0245_1320 :
    rowColumnCheck integerGrams directData pair0245 1320 = true := by
  apply row_decoded_column integerGrams directData pair0245 pair1320
    1320 pair_query1320.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0245 pair1320
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0245 pair1320
      3 50 23 55 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0245.permutations pair_query1320.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0245 pair1320
        245 1320 17 1 3 8 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0245 pair_query1320
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 23 55 50
        162 2 1 15 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0224 ordered_query3735
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 55 23 50
        179 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0256 ordered_query1591
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 23 55 3
        179 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3373 ordered_query3688
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 55 23 3
        162 2 6 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3405 ordered_query1544
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0178 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0245_1601 :
    rowColumnCheck integerGrams directData pair0245 1601 = true := by
  apply row_decoded_column integerGrams directData pair0245 pair1601
    1601 pair_query1601.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0245 pair1601
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0245 pair1601
      3 50 30 56 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0245.permutations pair_query1601.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0245 pair1601
        245 1601 17 1 3 9 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0245 pair_query1601
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 30 56 50
        160 2 1 15 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0231 ordered_query3802
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 56 30 50
        177 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0257 ordered_query2060
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 30 56 3
        177 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3380 ordered_query3755
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 56 30 3
        160 2 6 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3406 ordered_query2013
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0178 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0245_1833 :
    rowColumnCheck integerGrams directData pair0245 1833 = true := by
  apply row_decoded_column integerGrams directData pair0245 pair1833
    1833 pair_query1833.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0245 pair1833
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0245 pair1833
      3 50 37 57 0
      0 0 0 0
      pair_query0245.permutations pair_query1833.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0245 pair1833
        245 1833 17 1 3 10 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0245 pair_query1833
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 37 57 50
        129 2 1 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0238 ordered_query3869
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 57 37 50
        144 2 1 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0258 ordered_query2529
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 37 57 3
        144 2 21 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3387 ordered_query3822
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0598 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 57 37 3
        129 2 21 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3407 ordered_query2482
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0598 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0245_1863 :
    rowColumnCheck integerGrams directData pair0245 1863 = true := by
  apply row_decoded_column integerGrams directData pair0245 pair1863
    1863 pair_query1863.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0245 pair1863
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0245 pair1863
      3 50 38 58 0
      0 0 0 0
      pair_query0245.permutations pair_query1863.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0245 pair1863
        245 1863 17 1 3 11 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0245 pair_query1863
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 38 58 50
        137 2 9 26 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0239 ordered_query3936
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 58 38 50
        152 2 9 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0259 ordered_query2596
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 38 58 3
        152 2 23 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3388 ordered_query3889
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0662 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 58 38 3
        137 2 23 18 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3408 ordered_query2549
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0662 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0245_1892 :
    rowColumnCheck integerGrams directData pair0245 1892 = true := by
  apply row_decoded_column integerGrams directData pair0245 pair1892
    1892 pair_query1892.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0245 pair1892
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0245 pair1892
      3 50 39 59 0
      0 0 0 0
      pair_query0245.permutations pair_query1892.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0245 pair1892
        245 1892 17 1 3 12 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0245 pair_query1892
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 39 59 50
        9 2 9 26 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0240 ordered_query4003
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 59 39 50
        24 2 9 26 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0260 ordered_query2663
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 39 59 3
        24 2 23 18 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3389 ordered_query3956
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0662 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 59 39 3
        9 2 23 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3409 ordered_query2616
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0662 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0245_1920 :
    rowColumnCheck integerGrams directData pair0245 1920 = true := by
  apply row_decoded_column integerGrams directData pair0245 pair1920
    1920 pair_query1920.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0245 pair1920
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0245 pair1920
      3 50 40 60 0
      0 0 0 0
      pair_query0245.permutations pair_query1920.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0245 pair1920
        245 1920 17 1 3 13 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0245 pair_query1920
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 40 60 50
        1 1 3 33 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0241 ordered_query4070
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 60 40 50
        16 1 3 33 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0261 ordered_query2730
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 40 60 3
        16 1 23 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3390 ordered_query4023
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0933 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 60 40 3
        1 1 23 13 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3410 ordered_query2683
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0933 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0245_1947 :
    rowColumnCheck integerGrams directData pair0245 1947 = true := by
  apply row_decoded_column integerGrams directData pair0245 pair1947
    1947 pair_query1947.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0245 pair1947
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0245 pair1947
      3 50 41 61 0
      0 0 0 0
      pair_query0245.permutations pair_query1947.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0245 pair1947
        245 1947 17 1 3 14 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0245 pair_query1947
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 41 61 50
        133 3 0 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0242 ordered_query4137
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 61 41 50
        148 3 0 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0262 ordered_query2797
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 41 61 3
        148 3 14 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3391 ordered_query4090
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 61 41 3
        133 3 14 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3411 ordered_query2750
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0245_1973 :
    rowColumnCheck integerGrams directData pair0245 1973 = true := by
  apply row_decoded_column integerGrams directData pair0245 pair1973
    1973 pair_query1973.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0245 pair1973
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0245 pair1973
      3 50 42 62 0
      0 0 0 0
      pair_query0245.permutations pair_query1973.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0245 pair1973
        245 1973 17 1 3 15 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0245 pair_query1973
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 42 62 50
        197 3 0 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0243 ordered_query4204
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 62 42 50
        212 3 0 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0263 ordered_query2864
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 42 62 3
        212 3 14 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3392 ordered_query4157
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 62 42 3
        197 3 14 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3412 ordered_query2817
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0245_1998 :
    rowColumnCheck integerGrams directData pair0245 1998 = true := by
  apply row_decoded_column integerGrams directData pair0245 pair1998
    1998 pair_query1998.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0245 pair1998
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0245 pair1998
      3 50 43 63 0
      0 0 0 0
      pair_query0245.permutations pair_query1998.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0245 pair1998
        245 1998 17 1 3 16 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0245 pair_query1998
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 43 63 50
        193 3 0 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0244 ordered_query4271
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 63 43 50
        208 3 0 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0264 ordered_query2931
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 43 63 3
        208 3 14 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3393 ordered_query4224
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 63 43 3
        193 3 14 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3413 ordered_query2884
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0245_2022 :
    rowColumnCheck integerGrams directData pair0245 2022 = true := by
  apply row_decoded_column integerGrams directData pair0245 pair2022
    2022 pair_query2022.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0245 pair2022
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0245 pair2022
      3 50 44 64 0
      0 0 0 0
      pair_query0245.permutations pair_query2022.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0245 pair2022
        245 2022 17 1 3 17 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0245 pair_query2022
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 44 64 50
        131 3 0 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0245 ordered_query4338
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 64 44 50
        146 3 0 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0265 ordered_query2998
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 44 64 3
        146 3 14 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3394 ordered_query4291
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 64 44 3
        131 3 14 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3414 ordered_query2951
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0245_2045 :
    rowColumnCheck integerGrams directData pair0245 2045 = true := by
  apply row_decoded_column integerGrams directData pair0245 pair2045
    2045 pair_query2045.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0245 pair2045
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0245 pair2045
      3 50 45 65 0
      0 0 0 0
      pair_query0245.permutations pair_query2045.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0245 pair2045
        245 2045 17 1 3 18 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0245 pair_query2045
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 45 65 50
        163 3 0 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0246 ordered_query4405
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 65 45 50
        178 3 0 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0266 ordered_query3065
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 45 65 3
        178 3 14 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3395 ordered_query4358
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 65 45 3
        163 3 14 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3415 ordered_query3018
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0245_2067 :
    rowColumnCheck integerGrams directData pair0245 2067 = true := by
  apply row_decoded_column integerGrams directData pair0245 pair2067
    2067 pair_query2067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0245 pair2067
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0245 pair2067
      3 50 46 66 0
      0 0 0 0
      pair_query0245.permutations pair_query2067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0245 pair2067
        245 2067 17 1 3 19 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0245 pair_query2067
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 46 66 50
        161 3 0 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0247 ordered_query4472
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 66 46 50
        176 3 0 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0267 ordered_query3132
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 46 66 3
        176 3 14 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3396 ordered_query4425
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 66 46 3
        161 3 14 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3416 ordered_query3085
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0246_0246 :
    rowColumnCheck integerGrams directData pair0246 246 = true := by
  apply row_decoded_column integerGrams directData pair0246 pair0246
    246 pair_query0246.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0246 pair0246
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0246 pair0246
      3 51 3 51 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0246.permutations pair_query0246.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0246 pair0246
        246 246 149 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0246 pair_query0246
        holo_map149 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 3 51 51
        0 0 3 51 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0204 ordered_query3468
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0252 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 51 3 51
        149 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0252 ordered_query0252
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 3 51 3
        149 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query3420 ordered_query3420
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 51 3 3
        0 0 51 3 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3468 ordered_query0204
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3420 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0246_0308 :
    rowColumnCheck integerGrams directData pair0246 308 = true := by
  apply row_decoded_column integerGrams directData pair0246 pair0308
    308 pair_query0308.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0246 pair0308
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0246 pair0308
      3 51 4 50 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0246.permutations pair_query0308.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0246 pair0308
        246 308 149 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0246 pair_query0308
        holo_map149 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 4 50 51
        132 2 1 6 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0205 ordered_query3401
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 50 4 51
        17 1 3 4 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0251 ordered_query0319
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 4 50 3
        17 1 14 13 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3421 ordered_query3353
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0573 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 50 4 3
        132 2 15 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3467 ordered_query0271
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0430 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0246_0369 :
    rowColumnCheck integerGrams directData pair0246 369 = true := by
  apply row_decoded_column integerGrams directData pair0246 pair0369
    369 pair_query0369.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0246 pair0369
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0246 pair0369
      3 51 5 49 0
      0 0 0 0
      pair_query0246.permutations pair_query0369.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0246 pair0369
        246 369 149 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0246 pair_query0369
        holo_map149 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 5 49 51
        140 2 9 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0206 ordered_query3334
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 49 5 51
        25 2 9 2 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0250 ordered_query0386
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 5 49 3
        25 2 11 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3422 ordered_query3286
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0326 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 49 5 3
        140 2 15 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3466 ordered_query0338
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0438 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0246_0429 :
    rowColumnCheck integerGrams directData pair0246 429 = true := by
  apply row_decoded_column integerGrams directData pair0246 pair0429
    429 pair_query0429.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0246 pair0429
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0246 pair0429
      3 51 6 48 0
      0 0 0 0
      pair_query0246.permutations pair_query0429.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0246 pair0429
        246 429 149 3 0 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0246 pair_query0429
        holo_map149 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 6 48 51
        12 2 9 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0207 ordered_query3267
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 48 6 51
        153 2 9 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0249 ordered_query0453
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 6 48 3
        153 2 11 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3423 ordered_query3219
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0326 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 48 6 3
        12 2 15 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3465 ordered_query0405
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0438 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0246_0488 :
    rowColumnCheck integerGrams directData pair0246 488 = true := by
  apply row_decoded_column integerGrams directData pair0246 pair0488
    488 pair_query0488.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0246 pair0488
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0246 pair0488
      3 51 7 47 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0246.permutations pair_query0488.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0246 pair0488
        246 488 149 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0246 pair_query0488
        holo_map149 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 7 47 51
        4 1 3 8 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0208 ordered_query3200
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0128 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 47 7 51
        145 2 1 2 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0248 ordered_query0520
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 7 47 3
        145 2 11 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3424 ordered_query3152
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 47 7 3
        4 1 18 13 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3464 ordered_query0472
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0733 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0246_0724 :
    rowColumnCheck integerGrams directData pair0246 724 = true := by
  apply row_decoded_column integerGrams directData pair0246 pair0724
    724 pair_query0724.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0246 pair0724
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0246 pair0724
      3 51 11 53 0
      0 0 0 0
      pair_query0246.permutations pair_query0724.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0246 pair0724
        246 724 149 3 0 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0246 pair_query0724
        holo_map149 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 11 53 51
        68 1 3 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0212 ordered_query3602
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 53 11 51
        209 3 0 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0254 ordered_query0788
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 11 53 3
        209 3 13 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3428 ordered_query3554
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 53 11 3
        68 1 28 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3470 ordered_query0740
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1133 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0246_0937 :
    rowColumnCheck integerGrams directData pair0246 937 = true := by
  apply row_decoded_column integerGrams directData pair0246 pair0937
    937 pair_query0937.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0246 pair0937
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0246 pair0937
      3 51 15 52 0
      0 0 0 0
      pair_query0246.permutations pair_query0937.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0246 pair0937
        246 937 149 3 0 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0246 pair_query0937
        holo_map149 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 15 52 51
        64 1 3 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0216 ordered_query3535
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 52 15 51
        213 3 0 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0253 ordered_query1056
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 15 52 3
        213 3 12 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3432 ordered_query3487
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 52 15 3
        64 1 38 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3469 ordered_query1008
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1533 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0246_1921 :
    rowColumnCheck integerGrams directData pair0246 1921 = true := by
  apply row_decoded_column integerGrams directData pair0246 pair1921
    1921 pair_query1921.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0246 pair1921
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0246 pair1921
      3 51 40 61 0
      0 0 0 0
      pair_query0246.permutations pair_query1921.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0246 pair1921
        246 1921 149 3 0 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0246 pair_query1921
        holo_map149 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 40 61 51
        1 1 3 34 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0241 ordered_query4138
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 61 40 51
        148 3 0 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0262 ordered_query2731
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 40 61 3
        148 3 15 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3457 ordered_query4090
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 61 40 3
        1 1 24 13 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3478 ordered_query2683
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0973 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0246_1946 :
    rowColumnCheck integerGrams directData pair0246 1946 = true := by
  apply row_decoded_column integerGrams directData pair0246 pair1946
    1946 pair_query1946.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0246 pair1946
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0246 pair1946
      3 51 41 60 0
      0 0 0 0
      pair_query0246.permutations pair_query1946.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0246 pair1946
        246 1946 149 3 0 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0246 pair_query1946
        holo_map149 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 41 60 51
        133 3 0 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0242 ordered_query4071
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 60 41 51
        16 1 3 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0261 ordered_query2798
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 41 60 3
        16 1 24 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3458 ordered_query4023
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0973 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 60 41 3
        133 3 15 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3477 ordered_query2750
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0247_0247 :
    rowColumnCheck integerGrams directData pair0247 247 = true := by
  apply row_decoded_column integerGrams directData pair0247 pair0247
    247 pair_query0247.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0247 pair0247
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0247 pair0247
      3 52 3 52 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0247.permutations pair_query0247.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0247 pair0247
        247 247 213 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0247 pair_query0247
        holo_map213 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 3 52 52
        0 0 3 52 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0204 ordered_query3536
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 52 3 52
        213 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0253 ordered_query0253
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 3 52 3
        213 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query3487 ordered_query3487
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 52 3 3
        0 0 52 3 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3536 ordered_query0204
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3487 (by decide +kernel))
  · exact scalar030_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0247_0494 :
    rowColumnCheck integerGrams directData pair0247 494 = true := by
  apply row_decoded_column integerGrams directData pair0247 pair0494
    494 pair_query0494.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0247 pair0494
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0247 pair0494
      3 52 7 53 0
      0 0 0 0
      pair_query0247.permutations pair_query0494.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0247 pair0494
        247 494 213 3 0 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0247 pair_query0494
        holo_map213 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 7 53 52
        4 1 3 38 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0208 ordered_query3603
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 53 7 52
        209 3 0 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0254 ordered_query0521
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 7 53 3
        209 3 12 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3491 ordered_query3554
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 53 7 3
        4 1 28 13 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3537 ordered_query0472
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1133 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0247_0550 :
    rowColumnCheck integerGrams directData pair0247 550 = true := by
  apply row_decoded_column integerGrams directData pair0247 pair0550
    550 pair_query0550.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0247 pair0550
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0247 pair0550
      3 52 8 50 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0247.permutations pair_query0550.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0247 pair0550
        247 550 213 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0247 pair_query0550
        holo_map213 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 8 50 52
        196 2 1 6 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0209 ordered_query3402
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 50 8 52
        17 1 3 5 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0251 ordered_query0588
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 8 50 3
        17 1 15 13 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3492 ordered_query3353
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0613 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 50 8 3
        196 2 15 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3534 ordered_query0539
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0430 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0247_0607 :
    rowColumnCheck integerGrams directData pair0247 607 = true := by
  apply row_decoded_column integerGrams directData pair0247 pair0607
    607 pair_query0607.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0247 pair0607
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0247 pair0607
      3 52 9 49 0
      0 0 0 0
      pair_query0247.permutations pair_query0607.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0247 pair0607
        247 607 213 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0247 pair_query0607
        holo_map213 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 9 49 52
        204 2 9 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0210 ordered_query3335
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 49 9 52
        25 2 9 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0250 ordered_query0655
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0255 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 9 49 3
        25 2 12 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3493 ordered_query3286
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0354 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 49 9 3
        204 2 15 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3533 ordered_query0606
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0438 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0247_0663 :
    rowColumnCheck integerGrams directData pair0247 663 = true := by
  apply row_decoded_column integerGrams directData pair0247 pair0663
    663 pair_query0663.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0247 pair0663
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0247 pair0663
      3 52 10 48 0
      0 0 0 0
      pair_query0247.permutations pair_query0663.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0247 pair0663
        247 663 213 3 0 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0247 pair_query0663
        holo_map213 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 10 48 52
        76 2 9 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0211 ordered_query3268
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 48 10 52
        153 2 9 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0249 ordered_query0722
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0255 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 10 48 3
        153 2 12 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3494 ordered_query3219
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0354 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 48 10 3
        76 2 15 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3532 ordered_query0673
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0438 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0247_0718 :
    rowColumnCheck integerGrams directData pair0247 718 = true := by
  apply row_decoded_column integerGrams directData pair0247 pair0718
    718 pair_query0718.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0247 pair0718
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0247 pair0718
      3 52 11 47 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0247.permutations pair_query0718.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0247 pair0718
        247 718 213 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0247 pair_query0718
        holo_map213 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 11 47 52
        68 1 3 8 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0212 ordered_query3201
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0128 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 47 11 52
        145 2 1 3 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0248 ordered_query0789
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 11 47 3
        145 2 12 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3495 ordered_query3152
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0346 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 47 11 3
        68 1 18 13 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3531 ordered_query0740
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0733 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0247_0936 :
    rowColumnCheck integerGrams directData pair0247 936 = true := by
  apply row_decoded_column integerGrams directData pair0247 pair0936
    936 pair_query0936.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0247 pair0936
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0247 pair0936
      3 52 15 51 0
      0 0 0 0
      pair_query0247.permutations pair_query0936.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0247 pair0936
        247 936 213 3 0 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0247 pair_query0936
        holo_map213 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 15 51 52
        64 1 3 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0216 ordered_query3469
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 51 15 52
        149 3 0 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0252 ordered_query1057
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 15 51 3
        149 3 12 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3499 ordered_query3420
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 51 15 3
        64 1 28 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3535 ordered_query1008
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1133 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0247_1922 :
    rowColumnCheck integerGrams directData pair0247 1922 = true := by
  apply row_decoded_column integerGrams directData pair0247 pair1922
    1922 pair_query1922.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0247 pair1922
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0247 pair1922
      3 52 40 62 0
      0 0 0 0
      pair_query0247.permutations pair_query1922.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0247 pair1922
        247 1922 213 3 0 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0247 pair_query1922
        holo_map213 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 40 62 52
        1 1 3 35 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0241 ordered_query4206
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 62 40 52
        212 3 0 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0263 ordered_query2732
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 40 62 3
        212 3 15 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3524 ordered_query4157
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 62 40 3
        1 1 25 13 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3546 ordered_query2683
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1013 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0247_1971 :
    rowColumnCheck integerGrams directData pair0247 1971 = true := by
  apply row_decoded_column integerGrams directData pair0247 pair1971
    1971 pair_query1971.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0247 pair1971
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0247 pair1971
      3 52 42 60 0
      0 0 0 0
      pair_query0247.permutations pair_query1971.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0247 pair1971
        247 1971 213 3 0 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0247 pair_query1971
        holo_map213 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 42 60 52
        197 3 0 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0243 ordered_query4072
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 60 42 52
        16 1 3 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0261 ordered_query2866
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 42 60 3
        16 1 25 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3526 ordered_query4023
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 60 42 3
        197 3 15 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3544 ordered_query2817
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0248_0248 :
    rowColumnCheck integerGrams directData pair0248 248 = true := by
  apply row_decoded_column integerGrams directData pair0248 pair0248
    248 pair_query0248.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0248 pair0248
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0248 pair0248
      3 53 3 53 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0248.permutations pair_query0248.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0248 pair0248
        248 248 209 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0248 pair_query0248
        holo_map209 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 3 53 53
        0 0 3 53 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0204 ordered_query3604
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 53 3 53
        209 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0254 ordered_query0254
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 3 53 3
        209 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query3554 ordered_query3554
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 53 3 3
        0 0 53 3 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3604 ordered_query0204
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3554 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0248_0493 :
    rowColumnCheck integerGrams directData pair0248 493 = true := by
  apply row_decoded_column integerGrams directData pair0248 pair0493
    493 pair_query0493.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0248 pair0493
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0248 pair0493
      3 53 7 52 0
      0 0 0 0
      pair_query0248.permutations pair_query0493.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0248 pair0493
        248 493 209 3 0 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0248 pair_query0493
        holo_map209 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 7 52 53
        4 1 3 28 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0208 ordered_query3537
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 52 7 53
        213 3 0 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0253 ordered_query0522
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 7 52 3
        213 3 13 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3558 ordered_query3487
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 52 7 3
        4 1 38 13 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3603 ordered_query0472
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1533 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0248_0722 :
    rowColumnCheck integerGrams directData pair0248 722 = true := by
  apply row_decoded_column integerGrams directData pair0248 pair0722
    722 pair_query0722.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0248 pair0722
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0248 pair0722
      3 53 11 51 0
      0 0 0 0
      pair_query0248.permutations pair_query0722.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0248 pair0722
        248 722 209 3 0 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0248 pair_query0722
        holo_map209 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 11 51 53
        68 1 3 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0212 ordered_query3470
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 51 11 53
        149 3 0 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0252 ordered_query0790
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 11 51 3
        149 3 13 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3562 ordered_query3420
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 51 11 3
        68 1 38 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3602 ordered_query0740
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1533 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0248_0776 :
    rowColumnCheck integerGrams directData pair0248 776 = true := by
  apply row_decoded_column integerGrams directData pair0248 pair0776
    776 pair_query0776.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0248 pair0776
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0248 pair0776
      3 53 12 50 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0248.permutations pair_query0776.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0248 pair0776
        248 776 209 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0248 pair_query0776
        holo_map209 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 12 50 53
        192 2 1 6 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0213 ordered_query3403
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 50 12 53
        17 1 3 6 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0251 ordered_query0857
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 12 50 3
        17 1 16 13 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3563 ordered_query3353
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0653 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 50 12 3
        192 2 15 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3601 ordered_query0807
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0430 (by decide +kernel))
  · exact scalar030_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0248_0829 :
    rowColumnCheck integerGrams directData pair0248 829 = true := by
  apply row_decoded_column integerGrams directData pair0248 pair0829
    829 pair_query0829.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0248 pair0829
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0248 pair0829
      3 53 13 49 0
      0 0 0 0
      pair_query0248.permutations pair_query0829.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0248 pair0829
        248 829 209 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0248 pair_query0829
        holo_map209 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 13 49 53
        200 2 9 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0214 ordered_query3336
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 49 13 53
        25 2 9 4 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0250 ordered_query0924
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0256 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 13 49 3
        25 2 13 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3564 ordered_query3286
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0382 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 49 13 3
        200 2 15 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3600 ordered_query0874
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0438 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0248_0881 :
    rowColumnCheck integerGrams directData pair0248 881 = true := by
  apply row_decoded_column integerGrams directData pair0248 pair0881
    881 pair_query0881.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0248 pair0881
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0248 pair0881
      3 53 14 48 0
      0 0 0 0
      pair_query0248.permutations pair_query0881.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0248 pair0881
        248 881 209 3 0 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0248 pair_query0881
        holo_map209 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 14 48 53
        72 2 9 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0215 ordered_query3269
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 48 14 53
        153 2 9 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0249 ordered_query0991
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0256 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 14 48 3
        153 2 13 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3565 ordered_query3219
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0382 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 48 14 3
        72 2 15 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3599 ordered_query0941
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0438 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0248_0932 :
    rowColumnCheck integerGrams directData pair0248 932 = true := by
  apply row_decoded_column integerGrams directData pair0248 pair0932
    932 pair_query0932.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0248 pair0932
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0248 pair0932
      3 53 15 47 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0248.permutations pair_query0932.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0248 pair0932
        248 932 209 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0248 pair_query0932
        holo_map209 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 15 47 53
        64 1 3 8 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0216 ordered_query3202
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0128 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 47 15 53
        145 2 1 4 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0248 ordered_query1058
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 15 47 3
        145 2 13 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3566 ordered_query3152
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0374 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 47 15 3
        64 1 18 13 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3598 ordered_query1008
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0733 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0248_1923 :
    rowColumnCheck integerGrams directData pair0248 1923 = true := by
  apply row_decoded_column integerGrams directData pair0248 pair1923
    1923 pair_query1923.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0248 pair1923
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0248 pair1923
      3 53 40 63 0
      0 0 0 0
      pair_query0248.permutations pair_query1923.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0248 pair1923
        248 1923 209 3 0 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0248 pair_query1923
        holo_map209 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 40 63 53
        1 1 3 36 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0241 ordered_query4274
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 63 40 53
        208 3 0 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0264 ordered_query2733
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 40 63 3
        208 3 15 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3591 ordered_query4224
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 63 40 3
        1 1 26 13 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3614 ordered_query2683
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1053 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0248_1995 :
    rowColumnCheck integerGrams directData pair0248 1995 = true := by
  apply row_decoded_column integerGrams directData pair0248 pair1995
    1995 pair_query1995.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0248 pair1995
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0248 pair1995
      3 53 43 60 0
      0 0 0 0
      pair_query0248.permutations pair_query1995.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0248 pair1995
        248 1995 209 3 0 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0248 pair_query1995
        holo_map209 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 43 60 53
        193 3 0 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0244 ordered_query4073
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 60 43 53
        16 1 3 36 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0261 ordered_query2934
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 43 60 3
        16 1 26 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3594 ordered_query4023
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 60 43 3
        193 3 15 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3611 ordered_query2884
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0249_0249 :
    rowColumnCheck integerGrams directData pair0249 249 = true := by
  apply row_decoded_column integerGrams directData pair0249 pair0249
    249 pair_query0249.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0249 pair0249
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0249 pair0249
      3 54 3 54 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0249.permutations pair_query0249.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0249 pair0249
        249 249 147 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0249 pair_query0249
        holo_map147 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 3 54 54
        0 0 3 54 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0204 ordered_query3672
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0255 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 54 3 54
        147 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0255 ordered_query0255
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 3 54 3
        147 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query3621 ordered_query3621
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 54 3 3
        0 0 54 3 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3672 ordered_query0204
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3621 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0249_0986 :
    rowColumnCheck integerGrams directData pair0249 986 = true := by
  apply row_decoded_column integerGrams directData pair0249 pair0986
    986 pair_query0986.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0249 pair0986
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0249 pair0986
      3 54 16 50 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0249.permutations pair_query0986.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0249 pair0986
        249 986 147 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0249 pair_query0986
        holo_map147 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 16 50 54
        130 2 1 6 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0217 ordered_query3404
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 50 16 54
        17 1 3 7 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0251 ordered_query1126
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 16 50 3
        17 1 17 13 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3634 ordered_query3353
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0693 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 50 16 3
        130 2 15 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3668 ordered_query1075
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0430 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0249_1035 :
    rowColumnCheck integerGrams directData pair0249 1035 = true := by
  apply row_decoded_column integerGrams directData pair0249 pair1035
    1035 pair_query1035.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0249 pair1035
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0249 pair1035
      3 54 17 49 0
      0 0 0 0
      pair_query0249.permutations pair_query1035.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0249 pair1035
        249 1035 147 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0249 pair_query1035
        holo_map147 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 17 49 54
        138 2 9 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0218 ordered_query3337
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 49 17 54
        25 2 9 5 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0250 ordered_query1193
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0257 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 17 49 3
        25 2 14 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3635 ordered_query3286
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0410 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 49 17 3
        138 2 15 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3667 ordered_query1142
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0438 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0249_1083 :
    rowColumnCheck integerGrams directData pair0249 1083 = true := by
  apply row_decoded_column integerGrams directData pair0249 pair1083
    1083 pair_query1083.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0249 pair1083
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0249 pair1083
      3 54 18 48 0
      0 0 0 0
      pair_query0249.permutations pair_query1083.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0249 pair1083
        249 1083 147 3 0 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0249 pair_query1083
        holo_map147 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 18 48 54
        10 2 9 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0219 ordered_query3270
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 48 18 54
        153 2 9 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0249 ordered_query1260
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0257 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 18 48 3
        153 2 14 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3636 ordered_query3219
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0410 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 48 18 3
        10 2 15 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3666 ordered_query1209
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0438 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0249_1130 :
    rowColumnCheck integerGrams directData pair0249 1130 = true := by
  apply row_decoded_column integerGrams directData pair0249 pair1130
    1130 pair_query1130.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0249 pair1130
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0249 pair1130
      3 54 19 47 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0249.permutations pair_query1130.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0249 pair1130
        249 1130 147 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0249 pair_query1130
        holo_map147 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 19 47 54
        2 1 3 8 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0220 ordered_query3203
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0128 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 47 19 54
        145 2 1 5 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0248 ordered_query1327
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 19 47 3
        145 2 14 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3637 ordered_query3152
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0402 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 47 19 3
        2 1 18 13 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3665 ordered_query1276
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0733 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0249_1447 :
    rowColumnCheck integerGrams directData pair0249 1447 = true := by
  apply row_decoded_column integerGrams directData pair0249 pair1447
    1447 pair_query1447.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0249 pair1447
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0249 pair1447
      3 54 26 56 0
      0 0 0 0
      pair_query0249.permutations pair_query1447.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0249 pair1447
        249 1447 147 3 0 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0249 pair_query1447
        holo_map147 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 26 56 54
        34 1 3 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0227 ordered_query3806
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 56 26 54
        177 3 0 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0257 ordered_query1796
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 26 56 3
        177 3 13 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3644 ordered_query3755
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 56 26 3
        34 1 28 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3674 ordered_query1745
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1133 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0249_1705 :
    rowColumnCheck integerGrams directData pair0249 1705 = true := by
  apply row_decoded_column integerGrams directData pair0249 pair1705
    1705 pair_query1705.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0249 pair1705
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0249 pair1705
      3 54 33 55 0
      0 0 0 0
      pair_query0249.permutations pair_query1705.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0249 pair1705
        249 1705 147 3 0 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0249 pair_query1705
        holo_map147 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 33 55 54
        32 1 3 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0234 ordered_query3739
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 55 33 54
        179 3 0 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0256 ordered_query2265
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 33 55 3
        179 3 12 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3651 ordered_query3688
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 55 33 3
        32 1 38 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3673 ordered_query2214
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1533 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0249_1924 :
    rowColumnCheck integerGrams directData pair0249 1924 = true := by
  apply row_decoded_column integerGrams directData pair0249 pair1924
    1924 pair_query1924.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0249 pair1924
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0249 pair1924
      3 54 40 64 0
      0 0 0 0
      pair_query0249.permutations pair_query1924.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0249 pair1924
        249 1924 147 3 0 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0249 pair_query1924
        holo_map147 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 40 64 54
        1 1 3 37 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0241 ordered_query4342
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 64 40 54
        146 3 0 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0265 ordered_query2734
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 40 64 3
        146 3 15 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3658 ordered_query4291
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 64 40 3
        1 1 27 13 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3682 ordered_query2683
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1093 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0249_2018 :
    rowColumnCheck integerGrams directData pair0249 2018 = true := by
  apply row_decoded_column integerGrams directData pair0249 pair2018
    2018 pair_query2018.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0249 pair2018
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0249 pair2018
      3 54 44 60 0
      0 0 0 0
      pair_query0249.permutations pair_query2018.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0249 pair2018
        249 2018 147 3 0 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0249 pair_query2018
        holo_map147 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 44 60 54
        131 3 0 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0245 ordered_query4074
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 60 44 54
        16 1 3 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0261 ordered_query3002
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 44 60 3
        16 1 27 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3662 ordered_query4023
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 60 44 3
        131 3 15 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3678 ordered_query2951
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0250_0250 :
    rowColumnCheck integerGrams directData pair0250 250 = true := by
  apply row_decoded_column integerGrams directData pair0250 pair0250
    250 pair_query0250.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0250 pair0250
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0250 pair0250
      3 55 3 55 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0250.permutations pair_query0250.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0250 pair0250
        250 250 179 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0250 pair_query0250
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 3 55 55
        0 0 3 55 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0204 ordered_query3740
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0256 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 55 3 55
        179 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0256 ordered_query0256
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 3 55 3
        179 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query3688 ordered_query3688
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 55 3 3
        0 0 55 3 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3740 ordered_query0204
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3688 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0250_1139 :
    rowColumnCheck integerGrams directData pair0250 1139 = true := by
  apply row_decoded_column integerGrams directData pair0250 pair1139
    1139 pair_query1139.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0250 pair1139
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0250 pair1139
      3 55 19 56 0
      0 0 0 0
      pair_query0250.permutations pair_query1139.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0250 pair1139
        250 1139 179 3 0 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0250 pair_query1139
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 19 56 55
        2 1 3 38 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0220 ordered_query3807
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 56 19 55
        177 3 0 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0257 ordered_query1328
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 19 56 3
        177 3 12 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3704 ordered_query3755
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 56 19 3
        2 1 28 13 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3741 ordered_query1276
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1133 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0250_1315 :
    rowColumnCheck integerGrams directData pair0250 1315 = true := by
  apply row_decoded_column integerGrams directData pair0250 pair1315
    1315 pair_query1315.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0250 pair1315
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0250 pair1315
      3 55 23 50 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0250.permutations pair_query1315.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0250 pair1315
        250 1315 179 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0250 pair_query1315
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 23 50 55
        162 2 1 6 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0224 ordered_query3405
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 50 23 55
        17 1 3 8 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0251 ordered_query1596
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0128 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 23 50 3
        17 1 18 13 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3708 ordered_query3353
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0733 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 50 23 3
        162 2 15 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3735 ordered_query1544
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0430 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0250_1357 :
    rowColumnCheck integerGrams directData pair0250 1357 = true := by
  apply row_decoded_column integerGrams directData pair0250 pair1357
    1357 pair_query1357.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0250 pair1357
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0250 pair1357
      3 55 24 49 0
      0 0 0 0
      pair_query0250.permutations pair_query1357.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0250 pair1357
        250 1357 179 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0250 pair_query1357
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 24 49 55
        170 2 9 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0225 ordered_query3338
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 49 24 55
        25 2 9 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0250 ordered_query1663
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 24 49 3
        25 2 15 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3709 ordered_query3286
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0438 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 49 24 3
        170 2 15 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3734 ordered_query1611
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0438 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0250_1398 :
    rowColumnCheck integerGrams directData pair0250 1398 = true := by
  apply row_decoded_column integerGrams directData pair0250 pair1398
    1398 pair_query1398.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0250 pair1398
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0250 pair1398
      3 55 25 48 0
      0 0 0 0
      pair_query0250.permutations pair_query1398.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0250 pair1398
        250 1398 179 3 0 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0250 pair_query1398
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 25 48 55
        42 2 9 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0226 ordered_query3271
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 48 25 55
        153 2 9 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0249 ordered_query1730
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 25 48 3
        153 2 15 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3710 ordered_query3219
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0438 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 48 25 3
        42 2 15 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3733 ordered_query1678
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0438 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0250_1438 :
    rowColumnCheck integerGrams directData pair0250 1438 = true := by
  apply row_decoded_column integerGrams directData pair0250 pair1438
    1438 pair_query1438.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0250 pair1438
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0250 pair1438
      3 55 26 47 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0250.permutations pair_query1438.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0250 pair1438
        250 1438 179 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0250 pair_query1438
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 26 47 55
        34 1 3 8 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0227 ordered_query3204
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0128 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 47 26 55
        145 2 1 6 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0248 ordered_query1797
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 26 47 3
        145 2 15 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3711 ordered_query3152
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0430 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 47 26 3
        34 1 18 13 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3732 ordered_query1745
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0733 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0250_1704 :
    rowColumnCheck integerGrams directData pair0250 1704 = true := by
  apply row_decoded_column integerGrams directData pair0250 pair1704
    1704 pair_query1704.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0250 pair1704
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0250 pair1704
      3 55 33 54 0
      0 0 0 0
      pair_query0250.permutations pair_query1704.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0250 pair1704
        250 1704 179 3 0 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0250 pair_query1704
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 33 54 55
        32 1 3 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0234 ordered_query3673
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 54 33 55
        147 3 0 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0255 ordered_query2266
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 33 54 3
        147 3 12 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3718 ordered_query3621
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 54 33 3
        32 1 28 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3739 ordered_query2214
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1133 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0250_1925 :
    rowColumnCheck integerGrams directData pair0250 1925 = true := by
  apply row_decoded_column integerGrams directData pair0250 pair1925
    1925 pair_query1925.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0250 pair1925
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0250 pair1925
      3 55 40 65 0
      0 0 0 0
      pair_query0250.permutations pair_query1925.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0250 pair1925
        250 1925 179 3 0 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0250 pair_query1925
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 40 65 55
        1 1 3 38 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0241 ordered_query4410
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 65 40 55
        178 3 0 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0266 ordered_query2735
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 40 65 3
        178 3 15 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3725 ordered_query4358
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 65 40 3
        1 1 28 13 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3750 ordered_query2683
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1133 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0250_2040 :
    rowColumnCheck integerGrams directData pair0250 2040 = true := by
  apply row_decoded_column integerGrams directData pair0250 pair2040
    2040 pair_query2040.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0250 pair2040
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0250 pair2040
      3 55 45 60 0
      0 0 0 0
      pair_query0250.permutations pair_query2040.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0250 pair2040
        250 2040 179 3 0 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0250 pair_query2040
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 45 60 55
        163 3 0 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0246 ordered_query4075
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 60 45 55
        16 1 3 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0261 ordered_query3070
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 45 60 3
        16 1 28 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3730 ordered_query4023
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 60 45 3
        163 3 15 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3745 ordered_query3018
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0251_0251 :
    rowColumnCheck integerGrams directData pair0251 251 = true := by
  apply row_decoded_column integerGrams directData pair0251 pair0251
    251 pair_query0251.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0251 pair0251
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0251 pair0251
      3 56 3 56 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0251.permutations pair_query0251.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0251 pair0251
        251 251 177 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0251 pair_query0251
        holo_map177 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 3 56 56
        0 0 3 56 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0204 ordered_query3808
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0257 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 56 3 56
        177 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0257 ordered_query0257
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 3 56 3
        177 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query3755 ordered_query3755
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 56 3 3
        0 0 56 3 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3808 ordered_query0204
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3755 (by decide +kernel))
  · exact scalar030_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0251_1138 :
    rowColumnCheck integerGrams directData pair0251 1138 = true := by
  apply row_decoded_column integerGrams directData pair0251 pair1138
    1138 pair_query1138.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0251 pair1138
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0251 pair1138
      3 56 19 55 0
      0 0 0 0
      pair_query0251.permutations pair_query1138.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0251 pair1138
        251 1138 177 3 0 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0251 pair_query1138
        holo_map177 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 19 55 56
        2 1 3 28 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0220 ordered_query3741
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 55 19 56
        179 3 0 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0256 ordered_query1329
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 19 55 3
        179 3 13 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3771 ordered_query3688
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 55 19 3
        2 1 38 13 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3807 ordered_query1276
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1533 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0251_1445 :
    rowColumnCheck integerGrams directData pair0251 1445 = true := by
  apply row_decoded_column integerGrams directData pair0251 pair1445
    1445 pair_query1445.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0251 pair1445
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0251 pair1445
      3 56 26 54 0
      0 0 0 0
      pair_query0251.permutations pair_query1445.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0251 pair1445
        251 1445 177 3 0 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0251 pair_query1445
        holo_map177 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 26 54 56
        34 1 3 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0227 ordered_query3674
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 54 26 56
        147 3 0 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0255 ordered_query1798
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 26 54 3
        147 3 13 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3778 ordered_query3621
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 54 26 3
        34 1 38 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3806 ordered_query1745
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1533 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0251_1595 :
    rowColumnCheck integerGrams directData pair0251 1595 = true := by
  apply row_decoded_column integerGrams directData pair0251 pair1595
    1595 pair_query1595.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0251 pair1595
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0251 pair1595
      3 56 30 50 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0251.permutations pair_query1595.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0251 pair1595
        251 1595 177 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0251 pair_query1595
        holo_map177 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 30 50 56
        160 2 1 6 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0231 ordered_query3406
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 50 30 56
        17 1 3 9 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0251 ordered_query2066
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 30 50 3
        17 1 19 13 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3782 ordered_query3353
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0773 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 50 30 3
        160 2 15 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3802 ordered_query2013
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0430 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0251_1630 :
    rowColumnCheck integerGrams directData pair0251 1630 = true := by
  apply row_decoded_column integerGrams directData pair0251 pair1630
    1630 pair_query1630.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0251 pair1630
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0251 pair1630
      3 56 31 49 0
      0 0 0 0
      pair_query0251.permutations pair_query1630.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0251 pair1630
        251 1630 177 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0251 pair_query1630
        holo_map177 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 31 49 56
        168 2 9 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0232 ordered_query3339
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 49 31 56
        25 2 9 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0250 ordered_query2133
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 31 49 3
        25 2 16 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3783 ordered_query3286
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0466 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 49 31 3
        168 2 15 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3801 ordered_query2080
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0438 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0251_1664 :
    rowColumnCheck integerGrams directData pair0251 1664 = true := by
  apply row_decoded_column integerGrams directData pair0251 pair1664
    1664 pair_query1664.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0251 pair1664
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0251 pair1664
      3 56 32 48 0
      0 0 0 0
      pair_query0251.permutations pair_query1664.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0251 pair1664
        251 1664 177 3 0 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0251 pair_query1664
        holo_map177 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 32 48 56
        40 2 9 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0233 ordered_query3272
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 48 32 56
        153 2 9 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0249 ordered_query2200
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 32 48 3
        153 2 16 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3784 ordered_query3219
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0466 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 48 32 3
        40 2 15 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3800 ordered_query2147
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0438 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0251_1697 :
    rowColumnCheck integerGrams directData pair0251 1697 = true := by
  apply row_decoded_column integerGrams directData pair0251 pair1697
    1697 pair_query1697.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0251 pair1697
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0251 pair1697
      3 56 33 47 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0251.permutations pair_query1697.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0251 pair1697
        251 1697 177 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0251 pair_query1697
        holo_map177 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 33 47 56
        32 1 3 8 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0234 ordered_query3205
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0128 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 47 33 56
        145 2 1 7 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0248 ordered_query2267
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 33 47 3
        145 2 16 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3785 ordered_query3152
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0458 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 47 33 3
        32 1 18 13 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3799 ordered_query2214
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0733 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0251_1926 :
    rowColumnCheck integerGrams directData pair0251 1926 = true := by
  apply row_decoded_column integerGrams directData pair0251 pair1926
    1926 pair_query1926.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0251 pair1926
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0251 pair1926
      3 56 40 66 0
      0 0 0 0
      pair_query0251.permutations pair_query1926.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0251 pair1926
        251 1926 177 3 0 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0251 pair_query1926
        holo_map177 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 40 66 56
        1 1 3 39 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0241 ordered_query4478
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 66 40 56
        176 3 0 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0267 ordered_query2736
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 40 66 3
        176 3 15 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3792 ordered_query4425
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 66 40 3
        1 1 29 13 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3818 ordered_query2683
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1173 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0251_2061 :
    rowColumnCheck integerGrams directData pair0251 2061 = true := by
  apply row_decoded_column integerGrams directData pair0251 pair2061
    2061 pair_query2061.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0251 pair2061
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0251 pair2061
      3 56 46 60 0
      0 0 0 0
      pair_query0251.permutations pair_query2061.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0251 pair2061
        251 2061 177 3 0 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0251 pair_query2061
        holo_map177 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 46 60 56
        161 3 0 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0247 ordered_query4076
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 60 46 56
        16 1 3 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0261 ordered_query3138
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 46 60 3
        16 1 29 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3798 ordered_query4023
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 60 46 3
        161 3 15 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3812 ordered_query3085
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0252_0060 :
    rowColumnCheck integerGrams directData pair0252 60 = true := by
  apply row_decoded_column integerGrams directData pair0252 pair0060
    60 pair_query0060.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0252 pair0060
    23865452385123749400000000000 0 4
    (67398836537597635182308316120 + ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0252 pair0060
      3 57 0 60 67398836537597635182308316120
      (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110)
      pair_query0252.permutations pair_query0060.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0252 pair0060
        252 60 144 2 1 0 14
        1 1 67398836537597635182308316120 67398836537597635182308316120
        _ _ IntegerQuarticData.holo2 pair_query0252 pair_query0060
        holo_map144 holo_dim2 holo_nums2
        entry_holo2_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 0 60 57
        128 1 10 19 40
        1 1 (-39631453122590399246896669950) (-39631453122590399246896669950) IntegerQuarticData.mixed1
        ordered_query0201 ordered_query4077
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0419 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 60 0 57
        16 1 3 0 40
        1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1
        ordered_query0261 ordered_query0057
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0120 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 0 60 3
        16 1 10 13 40
        1 1 (-39631453122590399246896669950) (-39631453122590399246896669950) IntegerQuarticData.mixed1
        ordered_query3819 ordered_query4023
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0413 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 60 0 3
        128 1 9 0 40
        1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1
        ordered_query3879 ordered_query0003
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0360 (by decide +kernel))
  · exact scalar030_05

theorem coefficient_0252_0125 :
    rowColumnCheck integerGrams directData pair0252 125 = true := by
  apply row_decoded_column integerGrams directData pair0252 pair0125
    125 pair_query0125.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0252 pair0125
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0252 pair0125
      3 57 1 59 0
      0 0 0 0
      pair_query0252.permutations pair_query0125.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0252 pair0125
        252 125 144 2 1 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0252 pair_query0125
        holo_map144 holo_dim2 holo_nums2
        entry_holo2_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 1 59 57
        136 1 30 19 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0202 ordered_query4010
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1219 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 59 1 57
        24 2 9 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0260 ordered_query0124
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 1 59 3
        24 2 10 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3820 ordered_query3956
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 59 1 3
        136 1 9 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3878 ordered_query0070
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0380 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0252_0189 :
    rowColumnCheck integerGrams directData pair0252 189 = true := by
  apply row_decoded_column integerGrams directData pair0252 pair0189
    189 pair_query0189.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0252 pair0189
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0252 pair0189
      3 57 2 58 0
      0 0 0 0
      pair_query0252.permutations pair_query0189.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0252 pair0189
        252 189 144 2 1 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0252 pair_query0189
        holo_map144 holo_dim2 holo_nums2
        entry_holo2_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 2 58 57
        8 1 30 19 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0203 ordered_query3943
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1219 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 58 2 57
        152 2 9 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0259 ordered_query0191
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 2 58 3
        152 2 10 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3821 ordered_query3889
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 58 2 3
        8 1 9 20 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3877 ordered_query0137
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0380 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0252_0252 :
    rowColumnCheck integerGrams directData pair0252 252 = true := by
  apply row_decoded_column integerGrams directData pair0252 pair0252
    252 pair_query0252.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0252 pair0252
    23865452385123749400000000000 16 4
    (59470379323669476077822786880 + (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0252 pair0252
      3 57 3 57 59470379323669476077822786880
      47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960
      pair_query0252.permutations pair_query0252.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0252 pair0252
        252 252 144 2 1 1 14
        1 1 59470379323669476077822786880 59470379323669476077822786880
        _ _ IntegerQuarticData.holo2 pair_query0252 pair_query0252
        holo_map144 holo_dim2 holo_nums2
        entry_holo2_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 3 57 57
        0 0 3 57 67
        1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0
        ordered_query0204 ordered_query3876
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 57 3 57
        144 2 1 1 28
        1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2
        ordered_query0258 ordered_query0258
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 3 57 3
        144 2 10 10 28
        1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2
        ordered_query3822 ordered_query3822
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0290 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 57 3 3
        0 0 57 3 67
        1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0
        ordered_query3876 ordered_query0204
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3822 (by decide +kernel))
  · exact scalar030_07

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0252_0502 :
    rowColumnCheck integerGrams directData pair0252 502 = true := by
  apply row_decoded_column integerGrams directData pair0252 pair0502
    502 pair_query0502.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0252 pair0502
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0252 pair0502
      3 57 7 61 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0252.permutations pair_query0502.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0252 pair0502
        252 502 144 2 1 2 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0252 pair_query0502
        holo_map144 holo_dim2 holo_nums2
        entry_holo2_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 7 61 57
        4 1 3 19 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0208 ordered_query4144
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 61 7 57
        148 3 0 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0262 ordered_query0526
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 7 61 3
        148 3 7 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3826 ordered_query4090
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 61 7 3
        4 1 9 13 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3880 ordered_query0472
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0373 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0252_0733 :
    rowColumnCheck integerGrams directData pair0252 733 = true := by
  apply row_decoded_column integerGrams directData pair0252 pair0733
    733 pair_query0733.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0252 pair0733
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0252 pair0733
      3 57 11 62 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0252.permutations pair_query0733.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0252 pair0733
        252 733 144 2 1 3 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0252 pair_query0733
        holo_map144 holo_dim2 holo_nums2
        entry_holo2_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 11 62 57
        68 1 3 19 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0212 ordered_query4211
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 62 11 57
        212 3 0 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0263 ordered_query0794
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 11 62 3
        212 3 7 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3830 ordered_query4157
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 62 11 3
        68 1 9 13 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3881 ordered_query0740
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0373 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0252_0948 :
    rowColumnCheck integerGrams directData pair0252 948 = true := by
  apply row_decoded_column integerGrams directData pair0252 pair0948
    948 pair_query0948.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0252 pair0948
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0252 pair0948
      3 57 15 63 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0252.permutations pair_query0948.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0252 pair0948
        252 948 144 2 1 4 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0252 pair_query0948
        holo_map144 holo_dim2 holo_nums2
        entry_holo2_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 15 63 57
        64 1 3 19 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0216 ordered_query4278
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 63 15 57
        208 3 0 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0264 ordered_query1062
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 15 63 3
        208 3 7 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3834 ordered_query4224
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 63 15 3
        64 1 9 13 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3882 ordered_query1008
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0373 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0252_1147 :
    rowColumnCheck integerGrams directData pair0252 1147 = true := by
  apply row_decoded_column integerGrams directData pair0252 pair1147
    1147 pair_query1147.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0252 pair1147
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0252 pair1147
      3 57 19 64 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0252.permutations pair_query1147.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0252 pair1147
        252 1147 144 2 1 5 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0252 pair_query1147
        holo_map144 holo_dim2 holo_nums2
        entry_holo2_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 19 64 57
        2 1 3 19 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0220 ordered_query4345
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 64 19 57
        146 3 0 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0265 ordered_query1330
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 19 64 3
        146 3 7 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3838 ordered_query4291
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 64 19 3
        2 1 9 13 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3883 ordered_query1276
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0373 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0252_1456 :
    rowColumnCheck integerGrams directData pair0252 1456 = true := by
  apply row_decoded_column integerGrams directData pair0252 pair1456
    1456 pair_query1456.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0252 pair1456
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0252 pair1456
      3 57 26 65 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0252.permutations pair_query1456.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0252 pair1456
        252 1456 144 2 1 6 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0252 pair_query1456
        holo_map144 holo_dim2 holo_nums2
        entry_holo2_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 26 65 57
        34 1 3 19 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0227 ordered_query4412
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 65 26 57
        178 3 0 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0266 ordered_query1799
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 26 65 3
        178 3 7 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3845 ordered_query4358
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 65 26 3
        34 1 9 13 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3884 ordered_query1745
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0373 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0252_1716 :
    rowColumnCheck integerGrams directData pair0252 1716 = true := by
  apply row_decoded_column integerGrams directData pair0252 pair1716
    1716 pair_query1716.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0252 pair1716
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0252 pair1716
      3 57 33 66 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0252.permutations pair_query1716.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0252 pair1716
        252 1716 144 2 1 7 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0252 pair_query1716
        holo_map144 holo_dim2 holo_nums2
        entry_holo2_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 33 66 57
        32 1 3 19 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0234 ordered_query4479
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 66 33 57
        176 3 0 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0267 ordered_query2268
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 33 66 3
        176 3 7 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3852 ordered_query4425
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 66 33 3
        32 1 9 13 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3885 ordered_query2214
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0373 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0252_1826 :
    rowColumnCheck integerGrams directData pair0252 1826 = true := by
  apply row_decoded_column integerGrams directData pair0252 pair1826
    1826 pair_query1826.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0252 pair1826
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0252 pair1826
      3 57 37 50 0
      0 0 0 0
      pair_query0252.permutations pair_query1826.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0252 pair1826
        252 1826 144 2 1 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0252 pair_query1826
        holo_map144 holo_dim2 holo_nums2
        entry_holo2_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 37 50 57
        129 2 1 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0238 ordered_query3407
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 50 37 57
        17 1 3 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0251 ordered_query2536
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 37 50 3
        17 1 30 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3856 ordered_query3353
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1213 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 50 37 3
        129 2 24 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3869 ordered_query2482
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0682 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0252_1854 :
    rowColumnCheck integerGrams directData pair0252 1854 = true := by
  apply row_decoded_column integerGrams directData pair0252 pair1854
    1854 pair_query1854.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0252 pair1854
    23865452385123749400000000000 0 4
    (48757056057902854962638029692 + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0252 pair1854
      3 57 38 49 48757056057902854962638029692
      (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423)
      pair_query0252.permutations pair_query1854.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0252 pair1854
        252 1854 144 2 1 12 14
        1 1 48757056057902854962638029692 48757056057902854962638029692
        _ _ IntegerQuarticData.holo2 pair_query0252 pair_query1854
        holo_map144 holo_dim2 holo_nums2
        entry_holo2_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 38 49 57
        137 2 9 21 28
        (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0239 ordered_query3340
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0273 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 49 38 57
        25 2 9 21 28
        1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0250 ordered_query2603
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0273 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 38 49 3
        25 2 24 18 28
        (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query3857 ordered_query3286
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0690 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 49 38 3
        137 2 24 18 28
        1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query3868 ordered_query2549
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0690 (by decide +kernel))
  · exact scalar056_12

theorem coefficient_0252_1881 :
    rowColumnCheck integerGrams directData pair0252 1881 = true := by
  apply row_decoded_column integerGrams directData pair0252 pair1881
    1881 pair_query1881.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0252 pair1881
    23865452385123749400000000000 0 (-4)
    ((-48757056057902854962638029692) + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0252 pair1881
      3 57 39 48 (-48757056057902854962638029692)
      36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423
      pair_query0252.permutations pair_query1881.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0252 pair1881
        252 1881 144 2 1 13 14
        1 1 (-48757056057902854962638029692) (-48757056057902854962638029692)
        _ _ IntegerQuarticData.holo2 pair_query0252 pair_query1881
        holo_map144 holo_dim2 holo_nums2
        entry_holo2_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 39 48 57
        9 2 9 21 28
        1 1 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0240 ordered_query3273
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0273 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 48 39 57
        153 2 9 21 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0249 ordered_query2670
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0273 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 39 48 3
        153 2 24 18 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query3858 ordered_query3219
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0690 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 48 39 3
        9 2 24 18 28
        1 1 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query3867 ordered_query2616
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0690 (by decide +kernel))
  · exact scalar056_00

theorem coefficient_0252_1907 :
    rowColumnCheck integerGrams directData pair0252 1907 = true := by
  apply row_decoded_column integerGrams directData pair0252 pair1907
    1907 pair_query1907.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0252 pair1907
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0252 pair1907
      3 57 40 47 0
      0 0 0 0
      pair_query0252.permutations pair_query1907.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0252 pair1907
        252 1907 144 2 1 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0252 pair_query1907
        holo_map144 holo_dim2 holo_nums2
        entry_holo2_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 40 47 57
        1 1 3 20 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0241 ordered_query3206
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 47 40 57
        145 2 1 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0248 ordered_query2737
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 40 47 3
        145 2 24 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3859 ordered_query3152
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0682 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 47 40 3
        1 1 30 13 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3866 ordered_query2683
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1213 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0253_0059 :
    rowColumnCheck integerGrams directData pair0253 59 = true := by
  apply row_decoded_column integerGrams directData pair0253 pair0059
    59 pair_query0059.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0253 pair0059
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0253 pair0059
      3 58 0 59 0
      0 0 0 0
      pair_query0253.permutations pair_query0059.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0253 pair0059
        253 59 152 2 9 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0253 pair_query0059
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 0 59 58
        128 1 10 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0201 ordered_query4011
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0429 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 59 0 58
        24 2 9 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0260 ordered_query0058
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0252 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 0 59 3
        24 2 17 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3886 ordered_query3956
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0494 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 59 0 3
        128 1 39 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3945 ordered_query0003
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1560 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0253_0126 :
    rowColumnCheck integerGrams directData pair0253 126 = true := by
  apply row_decoded_column integerGrams directData pair0253 pair0126
    126 pair_query0126.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0253 pair0126
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0253 pair0126
      3 58 1 60 (-184442809528552495319483134050)
      (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325)
      pair_query0253.permutations pair_query0126.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0253 pair0126
        253 126 152 2 9 8 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0253 pair_query0126
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 1 60 58
        136 1 30 39 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0202 ordered_query4078
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 60 1 58
        16 1 3 1 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0261 ordered_query0125
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 1 60 3
        16 1 11 13 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query3887 ordered_query4023
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0453 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 60 1 3
        136 1 29 20 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query3946 ordered_query0070
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1180 (by decide +kernel))
  · exact scalar030_02

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0253_0188 :
    rowColumnCheck integerGrams directData pair0253 188 = true := by
  apply row_decoded_column integerGrams directData pair0253 pair0188
    188 pair_query0188.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0253 pair0188
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0253 pair0188
      3 58 2 57 0
      0 0 0 0
      pair_query0253.permutations pair_query0188.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0253 pair0188
        253 188 152 2 9 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0253 pair_query0188
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 2 57 58
        8 1 30 9 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0203 ordered_query3877
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 57 2 58
        144 2 1 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0258 ordered_query0192
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 2 57 3
        144 2 19 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3888 ordered_query3822
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0542 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 57 2 3
        8 1 19 20 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3943 ordered_query0137
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0780 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0253_0253 :
    rowColumnCheck integerGrams directData pair0253 253 = true := by
  apply row_decoded_column integerGrams directData pair0253 pair0253
    253 pair_query0253.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0253 pair0253
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0253 pair0253
      3 58 3 58 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0253.permutations pair_query0253.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0253 pair0253
        253 253 152 2 9 9 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0253 pair_query0253
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 3 58 58
        0 0 3 58 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0204 ordered_query3944
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 58 3 58
        152 2 9 9 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0259 ordered_query0259
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0261 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 3 58 3
        152 2 18 18 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query3889 ordered_query3889
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0522 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 58 3 3
        0 0 58 3 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query3944 ordered_query0204
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3889 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_0253_0442 :
    rowColumnCheck integerGrams directData pair0253 442 = true := by
  apply row_decoded_column integerGrams directData pair0253 pair0442
    442 pair_query0442.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0253 pair0442
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0253 pair0442
      3 58 6 61 0
      0 0 0 0
      pair_query0253.permutations pair_query0442.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0253 pair0442
        253 442 152 2 9 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0253 pair_query0442
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0128 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 6 61 58
        12 2 9 16 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0207 ordered_query4145
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 61 6 58
        148 3 0 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0262 ordered_query0460
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 6 61 3
        148 3 10 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3892 ordered_query4090
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 61 6 3
        12 2 7 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3947 ordered_query0405
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0214 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0253_0677 :
    rowColumnCheck integerGrams directData pair0253 677 = true := by
  apply row_decoded_column integerGrams directData pair0253 pair0677
    677 pair_query0677.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0253 pair0677
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0253 pair0677
      3 58 10 62 0
      0 0 0 0
      pair_query0253.permutations pair_query0677.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0253 pair0677
        253 677 152 2 9 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0253 pair_query0677
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 10 62 58
        76 2 9 16 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0211 ordered_query4212
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 62 10 58
        212 3 0 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0263 ordered_query0728
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 10 62 3
        212 3 10 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3896 ordered_query4157
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 62 10 3
        76 2 7 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3948 ordered_query0673
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0214 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0253_0896 :
    rowColumnCheck integerGrams directData pair0253 896 = true := by
  apply row_decoded_column integerGrams directData pair0253 pair0896
    896 pair_query0896.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0253 pair0896
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0253 pair0896
      3 58 14 63 0
      0 0 0 0
      pair_query0253.permutations pair_query0896.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0253 pair0896
        253 896 152 2 9 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0253 pair_query0896
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 14 63 58
        72 2 9 16 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0215 ordered_query4279
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 63 14 58
        208 3 0 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0264 ordered_query0996
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 14 63 3
        208 3 10 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3900 ordered_query4224
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 63 14 3
        72 2 7 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3949 ordered_query0941
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0214 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0253_1099 :
    rowColumnCheck integerGrams directData pair0253 1099 = true := by
  apply row_decoded_column integerGrams directData pair0253 pair1099
    1099 pair_query1099.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0253 pair1099
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0253 pair1099
      3 58 18 64 0
      0 0 0 0
      pair_query0253.permutations pair_query1099.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0253 pair1099
        253 1099 152 2 9 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0253 pair_query1099
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 18 64 58
        10 2 9 16 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0219 ordered_query4346
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 64 18 58
        146 3 0 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0265 ordered_query1264
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 18 64 3
        146 3 10 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3904 ordered_query4291
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 64 18 3
        10 2 7 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3950 ordered_query1209
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0214 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0253_1415 :
    rowColumnCheck integerGrams directData pair0253 1415 = true := by
  apply row_decoded_column integerGrams directData pair0253 pair1415
    1415 pair_query1415.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0253 pair1415
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0253 pair1415
      3 58 25 65 0
      0 0 0 0
      pair_query0253.permutations pair_query1415.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0253 pair1415
        253 1415 152 2 9 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0253 pair_query1415
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 25 65 58
        42 2 9 16 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0226 ordered_query4413
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 65 25 58
        178 3 0 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0266 ordered_query1733
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 25 65 3
        178 3 10 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3911 ordered_query4358
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 65 25 3
        42 2 7 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3951 ordered_query1678
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0214 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0253_1682 :
    rowColumnCheck integerGrams directData pair0253 1682 = true := by
  apply row_decoded_column integerGrams directData pair0253 pair1682
    1682 pair_query1682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0253 pair1682
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0253 pair1682
      3 58 32 66 0
      0 0 0 0
      pair_query0253.permutations pair_query1682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0253 pair1682
        253 1682 152 2 9 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0253 pair_query1682
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 32 66 58
        40 2 9 16 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0233 ordered_query4480
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 66 32 58
        176 3 0 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0267 ordered_query2202
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 32 66 3
        176 3 10 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3918 ordered_query4425
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 66 32 3
        40 2 7 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3952 ordered_query2147
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0214 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0253_1825 :
    rowColumnCheck integerGrams directData pair0253 1825 = true := by
  apply row_decoded_column integerGrams directData pair0253 pair1825
    1825 pair_query1825.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0253 pair1825
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0253 pair1825
      3 58 37 49 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query0253.permutations pair_query1825.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0253 pair1825
        253 1825 152 2 9 11 14
        (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0253 pair_query1825
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 37 49 58
        129 2 1 22 28
        1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0238 ordered_query3341
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 49 37 58
        25 2 9 20 28
        1 (-1) (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query0250 ordered_query2537
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 37 49 3
        25 2 25 18 28
        (-1) 1 (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query3923 ordered_query3286
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0718 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 49 37 3
        129 2 27 10 28
        (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query3935 ordered_query2482
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0766 (by decide +kernel))
  · exact scalar047_01

theorem coefficient_0253_1855 :
    rowColumnCheck integerGrams directData pair0253 1855 = true := by
  apply row_decoded_column integerGrams directData pair0253 pair1855
    1855 pair_query1855.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0253 pair1855
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0253 pair1855
      3 58 38 50 0
      0 0 0 0
      pair_query0253.permutations pair_query1855.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0253 pair1855
        253 1855 152 2 9 13 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0253 pair_query1855
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 38 50 58
        137 2 9 23 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0239 ordered_query3408
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0275 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 50 38 58
        17 1 3 21 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0251 ordered_query2604
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 38 50 3
        17 1 31 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3924 ordered_query3353
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 50 38 3
        137 2 26 18 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3936 ordered_query2549
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0746 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0253_1880 :
    rowColumnCheck integerGrams directData pair0253 1880 = true := by
  apply row_decoded_column integerGrams directData pair0253 pair1880
    1880 pair_query1880.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0253 pair1880
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0253 pair1880
      3 58 39 47 181455657647865285794310501300
      (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675)
      pair_query0253.permutations pair_query1880.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0253 pair1880
        253 1880 152 2 9 10 14
        (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0253 pair_query1880
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 39 47 58
        9 2 9 20 28
        1 1 (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query0240 ordered_query3207
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 47 39 58
        145 2 1 22 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0248 ordered_query2671
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 39 47 3
        145 2 27 10 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query3925 ordered_query3152
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0766 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 47 39 3
        9 2 25 18 28
        1 1 (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query3933 ordered_query2616
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0718 (by decide +kernel))
  · exact scalar030_00

theorem coefficient_0253_1908 :
    rowColumnCheck integerGrams directData pair0253 1908 = true := by
  apply row_decoded_column integerGrams directData pair0253 pair1908
    1908 pair_query1908.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0253 pair1908
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0253 pair1908
      3 58 40 48 0
      0 0 0 0
      pair_query0253.permutations pair_query1908.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0253 pair1908
        253 1908 152 2 9 12 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0253 pair_query1908
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 40 48 58
        1 1 3 21 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0241 ordered_query3274
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 48 40 58
        153 2 9 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0249 ordered_query2738
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0275 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 40 48 3
        153 2 26 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3926 ordered_query3219
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0746 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 48 40 3
        1 1 31 13 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3934 ordered_query2683
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1253 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0254_0058 :
    rowColumnCheck integerGrams directData pair0254 58 = true := by
  apply row_decoded_column integerGrams directData pair0254 pair0058
    58 pair_query0058.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0254 pair0058
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0254 pair0058
      3 59 0 58 0
      0 0 0 0
      pair_query0254.permutations pair_query0058.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0254 pair0058
        254 58 24 2 9 0 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0254 pair_query0058
        holo_map024 holo_dim2 holo_nums2
        entry_holo2_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 0 58 59
        128 1 10 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0201 ordered_query3945
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0439 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 58 0 59
        152 2 9 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0259 ordered_query0059
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0252 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 0 58 3
        152 2 17 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3953 ordered_query3889
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0494 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 58 0 3
        128 1 29 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4011 ordered_query0003
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1160 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0254_0123 :
    rowColumnCheck integerGrams directData pair0254 123 = true := by
  apply row_decoded_column integerGrams directData pair0254 pair0123
    123 pair_query0123.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0254 pair0123
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0254 pair0123
      3 59 1 57 0
      0 0 0 0
      pair_query0254.permutations pair_query0123.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0254 pair0123
        254 123 24 2 9 1 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0254 pair_query0123
        holo_map024 holo_dim2 holo_nums2
        entry_holo2_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 1 57 59
        136 1 30 9 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0202 ordered_query3878
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 57 1 59
        144 2 1 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0258 ordered_query0126
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 1 57 3
        144 2 18 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3954 ordered_query3822
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0514 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 57 1 3
        136 1 19 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4010 ordered_query0070
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0780 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0254_0191 :
    rowColumnCheck integerGrams directData pair0254 191 = true := by
  apply row_decoded_column integerGrams directData pair0254 pair0191
    191 pair_query0191.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0254 pair0191
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0254 pair0191
      3 59 2 60 (-184442809528552495319483134050)
      (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325)
      pair_query0254.permutations pair_query0191.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0254 pair0191
        254 191 24 2 9 8 14
        1 1 (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0254 pair_query0191
        holo_map024 holo_dim2 holo_nums2
        entry_holo2_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 2 60 59
        8 1 30 39 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0203 ordered_query4079
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 60 2 59
        16 1 3 2 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0261 ordered_query0193
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0122 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 2 60 3
        16 1 12 13 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query3955 ordered_query4023
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0493 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 60 2 3
        8 1 29 20 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query4013 ordered_query0137
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1180 (by decide +kernel))
  · exact scalar030_02

theorem coefficient_0254_0254 :
    rowColumnCheck integerGrams directData pair0254 254 = true := by
  apply row_decoded_column integerGrams directData pair0254 pair0254
    254 pair_query0254.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0254 pair0254
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0254 pair0254
      3 59 3 59 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0254.permutations pair_query0254.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0254 pair0254
        254 254 24 2 9 9 14
        1 1 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0254 pair_query0254
        holo_map024 holo_dim2 holo_nums2
        entry_holo2_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 3 59 59
        0 0 3 59 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0204 ordered_query4012
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0260 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 59 3 59
        24 2 9 9 28
        1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0260 ordered_query0260
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0261 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 3 59 3
        24 2 18 18 28
        1 1 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query3956 ordered_query3956
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0522 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 59 3 3
        0 0 59 3 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query4012 ordered_query0204
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3956 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_0254_0381 :
    rowColumnCheck integerGrams directData pair0254 381 = true := by
  apply row_decoded_column integerGrams directData pair0254 pair0381
    381 pair_query0381.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0254 pair0381
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0254 pair0381
      3 59 5 61 0
      0 0 0 0
      pair_query0254.permutations pair_query0381.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0254 pair0381
        254 381 24 2 9 2 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0254 pair_query0381
        holo_map024 holo_dim2 holo_nums2
        entry_holo2_0128 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 5 61 59
        140 2 9 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0206 ordered_query4146
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 61 5 59
        148 3 0 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0262 ordered_query0394
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 5 61 3
        148 3 9 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3958 ordered_query4090
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 61 5 3
        140 2 7 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4014 ordered_query0338
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0214 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0254_0620 :
    rowColumnCheck integerGrams directData pair0254 620 = true := by
  apply row_decoded_column integerGrams directData pair0254 pair0620
    620 pair_query0620.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0254 pair0620
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0254 pair0620
      3 59 9 62 0
      0 0 0 0
      pair_query0254.permutations pair_query0620.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0254 pair0620
        254 620 24 2 9 3 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0254 pair_query0620
        holo_map024 holo_dim2 holo_nums2
        entry_holo2_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 9 62 59
        204 2 9 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0210 ordered_query4213
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 62 9 59
        212 3 0 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0263 ordered_query0662
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 9 62 3
        212 3 9 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3962 ordered_query4157
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 62 9 3
        204 2 7 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4015 ordered_query0606
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0214 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0254_0843 :
    rowColumnCheck integerGrams directData pair0254 843 = true := by
  apply row_decoded_column integerGrams directData pair0254 pair0843
    843 pair_query0843.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0254 pair0843
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0254 pair0843
      3 59 13 63 0
      0 0 0 0
      pair_query0254.permutations pair_query0843.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0254 pair0843
        254 843 24 2 9 4 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0254 pair_query0843
        holo_map024 holo_dim2 holo_nums2
        entry_holo2_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 13 63 59
        200 2 9 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0214 ordered_query4280
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 63 13 59
        208 3 0 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0264 ordered_query0930
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 13 63 3
        208 3 9 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3966 ordered_query4224
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 63 13 3
        200 2 7 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4016 ordered_query0874
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0214 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0254_1050 :
    rowColumnCheck integerGrams directData pair0254 1050 = true := by
  apply row_decoded_column integerGrams directData pair0254 pair1050
    1050 pair_query1050.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0254 pair1050
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0254 pair1050
      3 59 17 64 0
      0 0 0 0
      pair_query0254.permutations pair_query1050.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0254 pair1050
        254 1050 24 2 9 5 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0254 pair_query1050
        holo_map024 holo_dim2 holo_nums2
        entry_holo2_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 17 64 59
        138 2 9 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0218 ordered_query4347
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 64 17 59
        146 3 0 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0265 ordered_query1198
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 17 64 3
        146 3 9 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3970 ordered_query4291
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 64 17 3
        138 2 7 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4017 ordered_query1142
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0214 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0254_1373 :
    rowColumnCheck integerGrams directData pair0254 1373 = true := by
  apply row_decoded_column integerGrams directData pair0254 pair1373
    1373 pair_query1373.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0254 pair1373
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0254 pair1373
      3 59 24 65 0
      0 0 0 0
      pair_query0254.permutations pair_query1373.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0254 pair1373
        254 1373 24 2 9 6 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0254 pair_query1373
        holo_map024 holo_dim2 holo_nums2
        entry_holo2_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 24 65 59
        170 2 9 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0225 ordered_query4414
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 65 24 59
        178 3 0 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0266 ordered_query1667
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 24 65 3
        178 3 9 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3977 ordered_query4358
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 65 24 3
        170 2 7 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4018 ordered_query1611
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0214 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0254_1647 :
    rowColumnCheck integerGrams directData pair0254 1647 = true := by
  apply row_decoded_column integerGrams directData pair0254 pair1647
    1647 pair_query1647.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0254 pair1647
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0254 pair1647
      3 59 31 66 0
      0 0 0 0
      pair_query0254.permutations pair_query1647.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0254 pair1647
        254 1647 24 2 9 7 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0254 pair_query1647
        holo_map024 holo_dim2 holo_nums2
        entry_holo2_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 31 66 59
        168 2 9 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0232 ordered_query4481
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 66 31 59
        176 3 0 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0267 ordered_query2136
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 31 66 3
        176 3 9 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3984 ordered_query4425
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 66 31 3
        168 2 7 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4019 ordered_query2080
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0214 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0254_1824 :
    rowColumnCheck integerGrams directData pair0254 1824 = true := by
  apply row_decoded_column integerGrams directData pair0254 pair1824
    1824 pair_query1824.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0254 pair1824
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0254 pair1824
      3 59 37 48 181455657647865285794310501300
      (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730)
      pair_query0254.permutations pair_query1824.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0254 pair1824
        254 1824 24 2 9 11 14
        1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0254 pair_query1824
        holo_map024 holo_dim2 holo_nums2
        entry_holo2_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 37 48 59
        129 2 1 23 28
        1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0238 ordered_query3275
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 48 37 59
        153 2 9 20 28
        (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query0249 ordered_query2538
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 37 48 3
        153 2 25 18 28
        (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query3990 ordered_query3219
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0718 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 48 37 3
        129 2 26 10 28
        (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query4001 ordered_query2482
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0738 (by decide +kernel))
  · exact scalar047_00

theorem coefficient_0254_1852 :
    rowColumnCheck integerGrams directData pair0254 1852 = true := by
  apply row_decoded_column integerGrams directData pair0254 pair1852
    1852 pair_query1852.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0254 pair1852
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0254 pair1852
      3 59 38 47 (-181455657647865285794310501300)
      34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675
      pair_query0254.permutations pair_query1852.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0254 pair1852
        254 1852 24 2 9 10 14
        1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0254 pair_query1852
        holo_map024 holo_dim2 holo_nums2
        entry_holo2_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 38 47 59
        137 2 9 20 28
        (-1) 1 (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query0239 ordered_query3208
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 47 38 59
        145 2 1 23 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0248 ordered_query2605
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 38 47 3
        145 2 26 10 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query3991 ordered_query3152
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0738 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 47 38 3
        137 2 25 18 28
        1 (-1) (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query4000 ordered_query2549
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0718 (by decide +kernel))
  · exact scalar030_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0254_1883 :
    rowColumnCheck integerGrams directData pair0254 1883 = true := by
  apply row_decoded_column integerGrams directData pair0254 pair1883
    1883 pair_query1883.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0254 pair1883
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0254 pair1883
      3 59 39 50 0
      0 0 0 0
      pair_query0254.permutations pair_query1883.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0254 pair1883
        254 1883 24 2 9 13 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0254 pair_query1883
        holo_map024 holo_dim2 holo_nums2
        entry_holo2_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 39 50 59
        9 2 9 23 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0240 ordered_query3409
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0275 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 50 39 59
        17 1 3 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0251 ordered_query2672
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 39 50 3
        17 1 32 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3992 ordered_query3353
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1293 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 50 39 3
        9 2 26 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4003 ordered_query2616
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0746 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0254_1909 :
    rowColumnCheck integerGrams directData pair0254 1909 = true := by
  apply row_decoded_column integerGrams directData pair0254 pair1909
    1909 pair_query1909.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0254 pair1909
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0254 pair1909
      3 59 40 49 0
      0 0 0 0
      pair_query0254.permutations pair_query1909.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0254 pair1909
        254 1909 24 2 9 12 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0254 pair_query1909
        holo_map024 holo_dim2 holo_nums2
        entry_holo2_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 40 49 59
        1 1 3 22 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0241 ordered_query3342
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 49 40 59
        25 2 9 23 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0250 ordered_query2739
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0275 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 40 49 3
        25 2 26 18 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3993 ordered_query3286
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0746 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 49 40 3
        1 1 32 13 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4002 ordered_query2683
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1293 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0255_0057 :
    rowColumnCheck integerGrams directData pair0255 57 = true := by
  apply row_decoded_column integerGrams directData pair0255 pair0057
    57 pair_query0057.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0255 pair0057
    23865452385123749400000000000 0 4
    ((-4375064988034342296894599400) + ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0255 pair0057
      3 60 0 57 (-4375064988034342296894599400)
      (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670)
      pair_query0255.permutations pair_query0057.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0255 pair0057
        255 57 16 1 3 0 20
        1 1 (-4375064988034342296894599400) (-4375064988034342296894599400)
        _ _ IntegerQuarticData.holo1 pair_query0255 pair_query0057
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 0 57 60
        128 1 10 9 40
        1 1 (-35964312992178502628690843850) (-35964312992178502628690843850) IntegerQuarticData.mixed1
        ordered_query0201 ordered_query3879
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0409 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 57 0 60
        144 2 1 0 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query0258 ordered_query0060
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 0 57 3
        144 2 17 10 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query4020 ordered_query3822
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0486 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 57 0 3
        128 1 19 0 40
        1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1
        ordered_query4077 ordered_query0003
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0760 (by decide +kernel))
  · exact scalar057_05

theorem coefficient_0255_0124 :
    rowColumnCheck integerGrams directData pair0255 124 = true := by
  apply row_decoded_column integerGrams directData pair0255 pair0124
    124 pair_query0124.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0255 pair0124
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0255 pair0124
      3 60 1 58 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0255.permutations pair_query0124.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0255 pair0124
        255 124 16 1 3 1 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0255 pair_query0124
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 1 58 60
        136 1 30 29 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0202 ordered_query3946
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 58 1 60
        152 2 9 8 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query0259 ordered_query0127
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0260 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 1 58 3
        152 2 19 18 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query4021 ordered_query3889
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0550 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 58 1 3
        136 1 39 20 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query4078 ordered_query0070
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1580 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0255_0190 :
    rowColumnCheck integerGrams directData pair0255 190 = true := by
  apply row_decoded_column integerGrams directData pair0255 pair0190
    190 pair_query0190.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0255 pair0190
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0255 pair0190
      3 60 2 59 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0255.permutations pair_query0190.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0255 pair0190
        255 190 16 1 3 2 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0255 pair_query0190
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 2 59 60
        8 1 30 29 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0203 ordered_query4013
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 59 2 60
        24 2 9 8 28
        1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query0260 ordered_query0194
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0260 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 2 59 3
        24 2 19 18 28
        1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query4022 ordered_query3956
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0550 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 59 2 3
        8 1 39 20 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query4079 ordered_query0137
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1580 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0255_0255 :
    rowColumnCheck integerGrams directData pair0255 255 = true := by
  apply row_decoded_column integerGrams directData pair0255 pair0255
    255 pair_query0255.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0255 pair0255
    23865452385123749400000000000 16 4
    (216693743492077617554804555540 + ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0255 pair0255
      3 60 3 60 216693743492077617554804555540
      (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520)
      pair_query0255.permutations pair_query0255.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0255 pair0255
        255 255 16 1 3 3 20
        1 1 216693743492077617554804555540 216693743492077617554804555540
        _ _ IntegerQuarticData.holo1 pair_query0255 pair_query0255
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 3 60 60
        0 0 3 60 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query0204 ordered_query4080
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0261 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 60 3 60
        16 1 3 3 40
        1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1
        ordered_query0261 ordered_query0261
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 3 60 3
        16 1 13 13 40
        1 1 61196694236783576917137692000 61196694236783576917137692000 IntegerQuarticData.mixed1
        ordered_query4023 ordered_query4023
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0533 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 60 3 3
        0 0 60 3 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query4080 ordered_query0204
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4023 (by decide +kernel))
  · exact scalar057_06

theorem coefficient_0255_0319 :
    rowColumnCheck integerGrams directData pair0255 319 = true := by
  apply row_decoded_column integerGrams directData pair0255 pair0319
    319 pair_query0319.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0255 pair0319
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0255 pair0319
      3 60 4 61 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0255.permutations pair_query0319.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0255 pair0319
        255 319 16 1 3 4 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0255 pair_query0319
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 4 61 60
        132 2 1 16 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0205 ordered_query4147
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 61 4 60
        148 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0262 ordered_query0328
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 4 61 3
        148 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query4024 ordered_query4090
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 61 4 3
        132 2 7 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query4081 ordered_query0271
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0206 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0255_0562 :
    rowColumnCheck integerGrams directData pair0255 562 = true := by
  apply row_decoded_column integerGrams directData pair0255 pair0562
    562 pair_query0562.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0255 pair0562
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0255 pair0562
      3 60 8 62 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0255.permutations pair_query0562.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0255 pair0562
        255 562 16 1 3 5 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0255 pair_query0562
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 8 62 60
        196 2 1 16 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0209 ordered_query4214
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 62 8 60
        212 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0263 ordered_query0596
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 8 62 3
        212 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query4028 ordered_query4157
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 62 8 3
        196 2 7 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query4082 ordered_query0539
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0206 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0255_0789 :
    rowColumnCheck integerGrams directData pair0255 789 = true := by
  apply row_decoded_column integerGrams directData pair0255 pair0789
    789 pair_query0789.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0255 pair0789
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0255 pair0789
      3 60 12 63 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0255.permutations pair_query0789.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0255 pair0789
        255 789 16 1 3 6 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0255 pair_query0789
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 12 63 60
        192 2 1 16 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0213 ordered_query4281
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 63 12 60
        208 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0264 ordered_query0864
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 12 63 3
        208 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query4032 ordered_query4224
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 63 12 3
        192 2 7 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query4083 ordered_query0807
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0206 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0255_1000 :
    rowColumnCheck integerGrams directData pair0255 1000 = true := by
  apply row_decoded_column integerGrams directData pair0255 pair1000
    1000 pair_query1000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0255 pair1000
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0255 pair1000
      3 60 16 64 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0255.permutations pair_query1000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0255 pair1000
        255 1000 16 1 3 7 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0255 pair_query1000
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 16 64 60
        130 2 1 16 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0217 ordered_query4348
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 64 16 60
        146 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0265 ordered_query1132
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 16 64 3
        146 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query4036 ordered_query4291
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 64 16 3
        130 2 7 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query4084 ordered_query1075
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0206 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0255_1330 :
    rowColumnCheck integerGrams directData pair0255 1330 = true := by
  apply row_decoded_column integerGrams directData pair0255 pair1330
    1330 pair_query1330.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0255 pair1330
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0255 pair1330
      3 60 23 65 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0255.permutations pair_query1330.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0255 pair1330
        255 1330 16 1 3 8 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0255 pair_query1330
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 23 65 60
        162 2 1 16 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0224 ordered_query4415
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 65 23 60
        178 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0266 ordered_query1601
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 23 65 3
        178 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query4043 ordered_query4358
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 65 23 3
        162 2 7 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query4085 ordered_query1544
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0206 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0255_1611 :
    rowColumnCheck integerGrams directData pair0255 1611 = true := by
  apply row_decoded_column integerGrams directData pair0255 pair1611
    1611 pair_query1611.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0255 pair1611
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0255 pair1611
      3 60 30 66 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0255.permutations pair_query1611.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0255 pair1611
        255 1611 16 1 3 9 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0255 pair_query1611
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 30 66 60
        160 2 1 16 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0231 ordered_query4482
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 66 30 60
        176 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0267 ordered_query2070
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 30 66 3
        176 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query4050 ordered_query4425
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 66 30 3
        160 2 7 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query4086 ordered_query2013
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0206 (by decide +kernel))
  · exact scalar057_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0255_1823 :
    rowColumnCheck integerGrams directData pair0255 1823 = true := by
  apply row_decoded_column integerGrams directData pair0255 pair1823
    1823 pair_query1823.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0255 pair1823
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0255 pair1823
      3 60 37 47 0
      0 0 0 0
      pair_query0255.permutations pair_query1823.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0255 pair1823
        255 1823 16 1 3 10 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0255 pair_query1823
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 37 47 60
        129 2 1 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0238 ordered_query3209
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 47 37 60
        145 2 1 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0248 ordered_query2539
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 37 47 3
        145 2 25 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4057 ordered_query3152
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0710 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 47 37 3
        129 2 25 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4067 ordered_query2482
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0710 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0255_1853 :
    rowColumnCheck integerGrams directData pair0255 1853 = true := by
  apply row_decoded_column integerGrams directData pair0255 pair1853
    1853 pair_query1853.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0255 pair1853
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0255 pair1853
      3 60 38 48 0
      0 0 0 0
      pair_query0255.permutations pair_query1853.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0255 pair1853
        255 1853 16 1 3 11 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0255 pair_query1853
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 38 48 60
        137 2 9 22 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0239 ordered_query3276
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0274 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 48 38 60
        153 2 9 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0249 ordered_query2606
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0274 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 38 48 3
        153 2 27 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4058 ordered_query3219
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0774 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 48 38 3
        137 2 27 18 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4068 ordered_query2549
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0774 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0255_1882 :
    rowColumnCheck integerGrams directData pair0255 1882 = true := by
  apply row_decoded_column integerGrams directData pair0255 pair1882
    1882 pair_query1882.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0255 pair1882
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0255 pair1882
      3 60 39 49 0
      0 0 0 0
      pair_query0255.permutations pair_query1882.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0255 pair1882
        255 1882 16 1 3 12 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0255 pair_query1882
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 39 49 60
        9 2 9 22 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0240 ordered_query3343
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0274 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 49 39 60
        25 2 9 22 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0250 ordered_query2673
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0274 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 39 49 3
        25 2 27 18 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4059 ordered_query3286
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0774 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 49 39 3
        9 2 27 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4069 ordered_query2616
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0774 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0255_1910 :
    rowColumnCheck integerGrams directData pair0255 1910 = true := by
  apply row_decoded_column integerGrams directData pair0255 pair1910
    1910 pair_query1910.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0255 pair1910
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0255 pair1910
      3 60 40 50 0
      0 0 0 0
      pair_query0255.permutations pair_query1910.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0255 pair1910
        255 1910 16 1 3 13 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0255 pair_query1910
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 40 50 60
        1 1 3 23 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0241 ordered_query3410
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 50 40 60
        17 1 3 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0251 ordered_query2740
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 40 50 3
        17 1 33 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4060 ordered_query3353
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1333 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 50 40 3
        1 1 33 13 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4070 ordered_query2683
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1333 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0255_1937 :
    rowColumnCheck integerGrams directData pair0255 1937 = true := by
  apply row_decoded_column integerGrams directData pair0255 pair1937
    1937 pair_query1937.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0255 pair1937
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0255 pair1937
      3 60 41 51 0
      0 0 0 0
      pair_query0255.permutations pair_query1937.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0255 pair1937
        255 1937 16 1 3 14 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0255 pair_query1937
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 41 51 60
        133 3 0 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0242 ordered_query3477
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 51 41 60
        149 3 0 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0252 ordered_query2807
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 41 51 3
        149 3 16 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4061 ordered_query3420
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 51 41 3
        133 3 16 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4071 ordered_query2750
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0255_1963 :
    rowColumnCheck integerGrams directData pair0255 1963 = true := by
  apply row_decoded_column integerGrams directData pair0255 pair1963
    1963 pair_query1963.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0255 pair1963
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0255 pair1963
      3 60 42 52 0
      0 0 0 0
      pair_query0255.permutations pair_query1963.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0255 pair1963
        255 1963 16 1 3 15 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0255 pair_query1963
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 42 52 60
        197 3 0 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0243 ordered_query3544
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 52 42 60
        213 3 0 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0253 ordered_query2874
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 42 52 3
        213 3 16 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4062 ordered_query3487
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 52 42 3
        197 3 16 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4072 ordered_query2817
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0255_1988 :
    rowColumnCheck integerGrams directData pair0255 1988 = true := by
  apply row_decoded_column integerGrams directData pair0255 pair1988
    1988 pair_query1988.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0255 pair1988
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0255 pair1988
      3 60 43 53 0
      0 0 0 0
      pair_query0255.permutations pair_query1988.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0255 pair1988
        255 1988 16 1 3 16 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0255 pair_query1988
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 43 53 60
        193 3 0 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0244 ordered_query3611
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 53 43 60
        209 3 0 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0254 ordered_query2941
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 43 53 3
        209 3 16 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4063 ordered_query3554
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 53 43 3
        193 3 16 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4073 ordered_query2884
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0255_2012 :
    rowColumnCheck integerGrams directData pair0255 2012 = true := by
  apply row_decoded_column integerGrams directData pair0255 pair2012
    2012 pair_query2012.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0255 pair2012
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0255 pair2012
      3 60 44 54 0
      0 0 0 0
      pair_query0255.permutations pair_query2012.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0255 pair2012
        255 2012 16 1 3 17 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0255 pair_query2012
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 44 54 60
        131 3 0 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0245 ordered_query3678
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 54 44 60
        147 3 0 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0255 ordered_query3008
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 44 54 3
        147 3 16 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4064 ordered_query3621
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 54 44 3
        131 3 16 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4074 ordered_query2951
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0255_2035 :
    rowColumnCheck integerGrams directData pair0255 2035 = true := by
  apply row_decoded_column integerGrams directData pair0255 pair2035
    2035 pair_query2035.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0255 pair2035
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0255 pair2035
      3 60 45 55 0
      0 0 0 0
      pair_query0255.permutations pair_query2035.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0255 pair2035
        255 2035 16 1 3 18 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0255 pair_query2035
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 45 55 60
        163 3 0 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0246 ordered_query3745
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 55 45 60
        179 3 0 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0256 ordered_query3075
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 45 55 3
        179 3 16 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4065 ordered_query3688
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 55 45 3
        163 3 16 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4075 ordered_query3018
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0255_2057 :
    rowColumnCheck integerGrams directData pair0255 2057 = true := by
  apply row_decoded_column integerGrams directData pair0255 pair2057
    2057 pair_query2057.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0255 pair2057
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0255 pair2057
      3 60 46 56 0
      0 0 0 0
      pair_query0255.permutations pair_query2057.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0255 pair2057
        255 2057 16 1 3 19 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0255 pair_query2057
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 46 56 60
        161 3 0 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0247 ordered_query3812
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 56 46 60
        177 3 0 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0257 ordered_query3142
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 46 56 3
        177 3 16 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4066 ordered_query3755
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 56 46 3
        161 3 16 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4076 ordered_query3085
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0256_0256 :
    rowColumnCheck integerGrams directData pair0256 256 = true := by
  apply row_decoded_column integerGrams directData pair0256 pair0256
    256 pair_query0256.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0256 pair0256
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0256 pair0256
      3 61 3 61 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0256.permutations pair_query0256.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0256 pair0256
        256 256 148 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0256 pair_query0256
        holo_map148 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 3 61 61
        0 0 3 61 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0204 ordered_query4148
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0262 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 61 3 61
        148 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0262 ordered_query0262
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 3 61 3
        148 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query4090 ordered_query4090
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 61 3 3
        0 0 61 3 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query4148 ordered_query0204
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4090 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0256_0318 :
    rowColumnCheck integerGrams directData pair0256 318 = true := by
  apply row_decoded_column integerGrams directData pair0256 pair0318
    318 pair_query0318.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0256 pair0318
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0256 pair0318
      3 61 4 60 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0256.permutations pair_query0318.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0256 pair0318
        256 318 148 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0256 pair_query0318
        holo_map148 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 4 60 61
        132 2 1 7 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0205 ordered_query4081
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 60 4 61
        16 1 3 4 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0261 ordered_query0329
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 4 60 3
        16 1 14 13 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4091 ordered_query4023
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0573 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 60 4 3
        132 2 16 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4147 ordered_query0271
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0458 (by decide +kernel))
  · exact scalar030_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0256_0379 :
    rowColumnCheck integerGrams directData pair0256 379 = true := by
  apply row_decoded_column integerGrams directData pair0256 pair0379
    379 pair_query0379.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0256 pair0379
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0256 pair0379
      3 61 5 59 0
      0 0 0 0
      pair_query0256.permutations pair_query0379.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0256 pair0379
        256 379 148 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0256 pair_query0379
        holo_map148 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 5 59 61
        140 2 9 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0206 ordered_query4014
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 59 5 61
        24 2 9 2 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0260 ordered_query0396
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 5 59 3
        24 2 11 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4092 ordered_query3956
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0326 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 59 5 3
        140 2 16 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4146 ordered_query0338
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0466 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0256_0439 :
    rowColumnCheck integerGrams directData pair0256 439 = true := by
  apply row_decoded_column integerGrams directData pair0256 pair0439
    439 pair_query0439.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0256 pair0439
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0256 pair0439
      3 61 6 58 0
      0 0 0 0
      pair_query0256.permutations pair_query0439.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0256 pair0439
        256 439 148 3 0 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0256 pair_query0439
        holo_map148 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 6 58 61
        12 2 9 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0207 ordered_query3947
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 58 6 61
        152 2 9 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0259 ordered_query0463
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 6 58 3
        152 2 11 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4093 ordered_query3889
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0326 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 58 6 3
        12 2 16 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4145 ordered_query0405
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0466 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0256_0498 :
    rowColumnCheck integerGrams directData pair0256 498 = true := by
  apply row_decoded_column integerGrams directData pair0256 pair0498
    498 pair_query0498.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0256 pair0498
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0256 pair0498
      3 61 7 57 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0256.permutations pair_query0498.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0256 pair0498
        256 498 148 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0256 pair_query0498
        holo_map148 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 7 57 61
        4 1 3 9 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0208 ordered_query3880
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 57 7 61
        144 2 1 2 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0258 ordered_query0530
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 7 57 3
        144 2 11 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4094 ordered_query3822
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 57 7 3
        4 1 19 13 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4144 ordered_query0472
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0773 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0256_0734 :
    rowColumnCheck integerGrams directData pair0256 734 = true := by
  apply row_decoded_column integerGrams directData pair0256 pair0734
    734 pair_query0734.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0256 pair0734
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0256 pair0734
      3 61 11 63 0
      0 0 0 0
      pair_query0256.permutations pair_query0734.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0256 pair0734
        256 734 148 3 0 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0256 pair_query0734
        holo_map148 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 11 63 61
        68 1 3 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0212 ordered_query4282
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 63 11 61
        208 3 0 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0264 ordered_query0798
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 11 63 3
        208 3 13 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4098 ordered_query4224
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 63 11 3
        68 1 29 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4150 ordered_query0740
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1173 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0256_0947 :
    rowColumnCheck integerGrams directData pair0256 947 = true := by
  apply row_decoded_column integerGrams directData pair0256 pair0947
    947 pair_query0947.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0256 pair0947
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0256 pair0947
      3 61 15 62 0
      0 0 0 0
      pair_query0256.permutations pair_query0947.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0256 pair0947
        256 947 148 3 0 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0256 pair_query0947
        holo_map148 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 15 62 61
        64 1 3 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0216 ordered_query4215
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 62 15 61
        212 3 0 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0263 ordered_query1066
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 15 62 3
        212 3 12 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4102 ordered_query4157
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 62 15 3
        64 1 39 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4149 ordered_query1008
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1573 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0256_1911 :
    rowColumnCheck integerGrams directData pair0256 1911 = true := by
  apply row_decoded_column integerGrams directData pair0256 pair1911
    1911 pair_query1911.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0256 pair1911
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0256 pair1911
      3 61 40 51 0
      0 0 0 0
      pair_query0256.permutations pair_query1911.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0256 pair1911
        256 1911 148 3 0 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0256 pair_query1911
        holo_map148 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 40 51 61
        1 1 3 24 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0241 ordered_query3478
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 51 40 61
        149 3 0 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0252 ordered_query2741
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 40 51 3
        149 3 17 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4127 ordered_query3420
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 51 40 3
        1 1 34 13 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4138 ordered_query2683
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1373 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0256_1936 :
    rowColumnCheck integerGrams directData pair0256 1936 = true := by
  apply row_decoded_column integerGrams directData pair0256 pair1936
    1936 pair_query1936.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0256 pair1936
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0256 pair1936
      3 61 41 50 0
      0 0 0 0
      pair_query0256.permutations pair_query1936.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0256 pair1936
        256 1936 148 3 0 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0256 pair_query1936
        holo_map148 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 41 50 61
        133 3 0 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0242 ordered_query3411
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 50 41 61
        17 1 3 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0251 ordered_query2808
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 41 50 3
        17 1 34 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4128 ordered_query3353
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1373 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 50 41 3
        133 3 17 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4137 ordered_query2750
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0257_0257 :
    rowColumnCheck integerGrams directData pair0257 257 = true := by
  apply row_decoded_column integerGrams directData pair0257 pair0257
    257 pair_query0257.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0257 pair0257
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0257 pair0257
      3 62 3 62 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0257.permutations pair_query0257.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0257 pair0257
        257 257 212 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0257 pair_query0257
        holo_map212 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 3 62 62
        0 0 3 62 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0204 ordered_query4216
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0263 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 62 3 62
        212 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0263 ordered_query0263
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 3 62 3
        212 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query4157 ordered_query4157
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 62 3 3
        0 0 62 3 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query4216 ordered_query0204
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4157 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0257_0504 :
    rowColumnCheck integerGrams directData pair0257 504 = true := by
  apply row_decoded_column integerGrams directData pair0257 pair0504
    504 pair_query0504.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0257 pair0504
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0257 pair0504
      3 62 7 63 0
      0 0 0 0
      pair_query0257.permutations pair_query0504.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0257 pair0504
        257 504 212 3 0 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0257 pair_query0504
        holo_map212 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 7 63 62
        4 1 3 39 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0208 ordered_query4283
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 63 7 62
        208 3 0 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0264 ordered_query0531
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 7 63 3
        208 3 12 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4161 ordered_query4224
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 63 7 3
        4 1 29 13 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4217 ordered_query0472
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1173 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0257_0560 :
    rowColumnCheck integerGrams directData pair0257 560 = true := by
  apply row_decoded_column integerGrams directData pair0257 pair0560
    560 pair_query0560.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0257 pair0560
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0257 pair0560
      3 62 8 60 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0257.permutations pair_query0560.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0257 pair0560
        257 560 212 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0257 pair_query0560
        holo_map212 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 8 60 62
        196 2 1 7 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0209 ordered_query4082
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 60 8 62
        16 1 3 5 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0261 ordered_query0598
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 8 60 3
        16 1 15 13 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4162 ordered_query4023
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0613 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 60 8 3
        196 2 16 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4214 ordered_query0539
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0458 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0257_0617 :
    rowColumnCheck integerGrams directData pair0257 617 = true := by
  apply row_decoded_column integerGrams directData pair0257 pair0617
    617 pair_query0617.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0257 pair0617
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0257 pair0617
      3 62 9 59 0
      0 0 0 0
      pair_query0257.permutations pair_query0617.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0257 pair0617
        257 617 212 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0257 pair_query0617
        holo_map212 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 9 59 62
        204 2 9 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0210 ordered_query4015
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 59 9 62
        24 2 9 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0260 ordered_query0665
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0255 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 9 59 3
        24 2 12 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4163 ordered_query3956
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0354 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 59 9 3
        204 2 16 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4213 ordered_query0606
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0466 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0257_0673 :
    rowColumnCheck integerGrams directData pair0257 673 = true := by
  apply row_decoded_column integerGrams directData pair0257 pair0673
    673 pair_query0673.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0257 pair0673
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0257 pair0673
      3 62 10 58 0
      0 0 0 0
      pair_query0257.permutations pair_query0673.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0257 pair0673
        257 673 212 3 0 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0257 pair_query0673
        holo_map212 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 10 58 62
        76 2 9 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0211 ordered_query3948
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 58 10 62
        152 2 9 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0259 ordered_query0732
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0255 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 10 58 3
        152 2 12 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4164 ordered_query3889
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0354 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 58 10 3
        76 2 16 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4212 ordered_query0673
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0466 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0257_0728 :
    rowColumnCheck integerGrams directData pair0257 728 = true := by
  apply row_decoded_column integerGrams directData pair0257 pair0728
    728 pair_query0728.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0257 pair0728
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0257 pair0728
      3 62 11 57 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0257.permutations pair_query0728.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0257 pair0728
        257 728 212 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0257 pair_query0728
        holo_map212 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 11 57 62
        68 1 3 9 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0212 ordered_query3881
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 57 11 62
        144 2 1 3 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0258 ordered_query0799
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 11 57 3
        144 2 12 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4165 ordered_query3822
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0346 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 57 11 3
        68 1 19 13 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4211 ordered_query0740
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0773 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0257_0946 :
    rowColumnCheck integerGrams directData pair0257 946 = true := by
  apply row_decoded_column integerGrams directData pair0257 pair0946
    946 pair_query0946.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0257 pair0946
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0257 pair0946
      3 62 15 61 0
      0 0 0 0
      pair_query0257.permutations pair_query0946.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0257 pair0946
        257 946 212 3 0 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0257 pair_query0946
        holo_map212 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 15 61 62
        64 1 3 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0216 ordered_query4149
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 61 15 62
        148 3 0 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0262 ordered_query1067
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 15 61 3
        148 3 12 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4169 ordered_query4090
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 61 15 3
        64 1 29 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4215 ordered_query1008
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1173 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0257_1912 :
    rowColumnCheck integerGrams directData pair0257 1912 = true := by
  apply row_decoded_column integerGrams directData pair0257 pair1912
    1912 pair_query1912.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0257 pair1912
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0257 pair1912
      3 62 40 52 0
      0 0 0 0
      pair_query0257.permutations pair_query1912.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0257 pair1912
        257 1912 212 3 0 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0257 pair_query1912
        holo_map212 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 40 52 62
        1 1 3 25 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0241 ordered_query3546
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 52 40 62
        213 3 0 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0253 ordered_query2742
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 40 52 3
        213 3 17 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4194 ordered_query3487
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 52 40 3
        1 1 35 13 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4206 ordered_query2683
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1413 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0257_1961 :
    rowColumnCheck integerGrams directData pair0257 1961 = true := by
  apply row_decoded_column integerGrams directData pair0257 pair1961
    1961 pair_query1961.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0257 pair1961
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0257 pair1961
      3 62 42 50 0
      0 0 0 0
      pair_query0257.permutations pair_query1961.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0257 pair1961
        257 1961 212 3 0 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0257 pair_query1961
        holo_map212 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 42 50 62
        197 3 0 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0243 ordered_query3412
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 50 42 62
        17 1 3 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0251 ordered_query2876
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 42 50 3
        17 1 35 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4196 ordered_query3353
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1413 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 50 42 3
        197 3 17 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4204 ordered_query2817
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0258_0258 :
    rowColumnCheck integerGrams directData pair0258 258 = true := by
  apply row_decoded_column integerGrams directData pair0258 pair0258
    258 pair_query0258.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0258 pair0258
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0258 pair0258
      3 63 3 63 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0258.permutations pair_query0258.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0258 pair0258
        258 258 208 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0258 pair_query0258
        holo_map208 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 3 63 63
        0 0 3 63 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0204 ordered_query4284
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0264 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 63 3 63
        208 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0264 ordered_query0264
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 3 63 3
        208 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query4224 ordered_query4224
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 63 3 3
        0 0 63 3 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query4284 ordered_query0204
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4224 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0258_0503 :
    rowColumnCheck integerGrams directData pair0258 503 = true := by
  apply row_decoded_column integerGrams directData pair0258 pair0503
    503 pair_query0503.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0258 pair0503
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0258 pair0503
      3 63 7 62 0
      0 0 0 0
      pair_query0258.permutations pair_query0503.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0258 pair0503
        258 503 208 3 0 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0258 pair_query0503
        holo_map208 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 7 62 63
        4 1 3 29 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0208 ordered_query4217
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 62 7 63
        212 3 0 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0263 ordered_query0532
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 7 62 3
        212 3 13 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4228 ordered_query4157
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 62 7 3
        4 1 39 13 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4283 ordered_query0472
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1573 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0258_0732 :
    rowColumnCheck integerGrams directData pair0258 732 = true := by
  apply row_decoded_column integerGrams directData pair0258 pair0732
    732 pair_query0732.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0258 pair0732
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0258 pair0732
      3 63 11 61 0
      0 0 0 0
      pair_query0258.permutations pair_query0732.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0258 pair0732
        258 732 208 3 0 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0258 pair_query0732
        holo_map208 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 11 61 63
        68 1 3 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0212 ordered_query4150
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 61 11 63
        148 3 0 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0262 ordered_query0800
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 11 61 3
        148 3 13 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4232 ordered_query4090
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 61 11 3
        68 1 39 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4282 ordered_query0740
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1573 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0258_0786 :
    rowColumnCheck integerGrams directData pair0258 786 = true := by
  apply row_decoded_column integerGrams directData pair0258 pair0786
    786 pair_query0786.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0258 pair0786
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0258 pair0786
      3 63 12 60 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0258.permutations pair_query0786.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0258 pair0786
        258 786 208 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0258 pair_query0786
        holo_map208 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 12 60 63
        192 2 1 7 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0213 ordered_query4083
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 60 12 63
        16 1 3 6 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0261 ordered_query0867
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 12 60 3
        16 1 16 13 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4233 ordered_query4023
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0653 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 60 12 3
        192 2 16 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4281 ordered_query0807
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0458 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0258_0839 :
    rowColumnCheck integerGrams directData pair0258 839 = true := by
  apply row_decoded_column integerGrams directData pair0258 pair0839
    839 pair_query0839.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0258 pair0839
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0258 pair0839
      3 63 13 59 0
      0 0 0 0
      pair_query0258.permutations pair_query0839.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0258 pair0839
        258 839 208 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0258 pair_query0839
        holo_map208 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 13 59 63
        200 2 9 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0214 ordered_query4016
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 59 13 63
        24 2 9 4 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0260 ordered_query0934
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0256 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 13 59 3
        24 2 13 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4234 ordered_query3956
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0382 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 59 13 3
        200 2 16 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4280 ordered_query0874
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0466 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0258_0891 :
    rowColumnCheck integerGrams directData pair0258 891 = true := by
  apply row_decoded_column integerGrams directData pair0258 pair0891
    891 pair_query0891.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0258 pair0891
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0258 pair0891
      3 63 14 58 0
      0 0 0 0
      pair_query0258.permutations pair_query0891.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0258 pair0891
        258 891 208 3 0 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0258 pair_query0891
        holo_map208 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 14 58 63
        72 2 9 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0215 ordered_query3949
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 58 14 63
        152 2 9 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0259 ordered_query1001
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0256 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 14 58 3
        152 2 13 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4235 ordered_query3889
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0382 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 58 14 3
        72 2 16 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4279 ordered_query0941
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0466 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0258_0942 :
    rowColumnCheck integerGrams directData pair0258 942 = true := by
  apply row_decoded_column integerGrams directData pair0258 pair0942
    942 pair_query0942.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0258 pair0942
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0258 pair0942
      3 63 15 57 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0258.permutations pair_query0942.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0258 pair0942
        258 942 208 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0258 pair_query0942
        holo_map208 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 15 57 63
        64 1 3 9 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0216 ordered_query3882
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 57 15 63
        144 2 1 4 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0258 ordered_query1068
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 15 57 3
        144 2 13 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4236 ordered_query3822
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0374 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 57 15 3
        64 1 19 13 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4278 ordered_query1008
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0773 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0258_1913 :
    rowColumnCheck integerGrams directData pair0258 1913 = true := by
  apply row_decoded_column integerGrams directData pair0258 pair1913
    1913 pair_query1913.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0258 pair1913
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0258 pair1913
      3 63 40 53 0
      0 0 0 0
      pair_query0258.permutations pair_query1913.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0258 pair1913
        258 1913 208 3 0 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0258 pair_query1913
        holo_map208 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 40 53 63
        1 1 3 26 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0241 ordered_query3614
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 53 40 63
        209 3 0 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0254 ordered_query2743
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 40 53 3
        209 3 17 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4261 ordered_query3554
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 53 40 3
        1 1 36 13 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4274 ordered_query2683
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1453 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0258_1985 :
    rowColumnCheck integerGrams directData pair0258 1985 = true := by
  apply row_decoded_column integerGrams directData pair0258 pair1985
    1985 pair_query1985.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0258 pair1985
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0258 pair1985
      3 63 43 50 0
      0 0 0 0
      pair_query0258.permutations pair_query1985.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0258 pair1985
        258 1985 208 3 0 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0258 pair_query1985
        holo_map208 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 43 50 63
        193 3 0 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0244 ordered_query3413
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 50 43 63
        17 1 3 26 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0251 ordered_query2944
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 43 50 3
        17 1 36 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4264 ordered_query3353
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1453 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 50 43 3
        193 3 17 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4271 ordered_query2884
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0259_0259 :
    rowColumnCheck integerGrams directData pair0259 259 = true := by
  apply row_decoded_column integerGrams directData pair0259 pair0259
    259 pair_query0259.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0259 pair0259
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0259 pair0259
      3 64 3 64 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0259.permutations pair_query0259.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0259 pair0259
        259 259 146 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0259 pair_query0259
        holo_map146 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 3 64 64
        0 0 3 64 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0204 ordered_query4352
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0265 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 64 3 64
        146 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0265 ordered_query0265
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 3 64 3
        146 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query4291 ordered_query4291
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 64 3 3
        0 0 64 3 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query4352 ordered_query0204
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4291 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0259_0996 :
    rowColumnCheck integerGrams directData pair0259 996 = true := by
  apply row_decoded_column integerGrams directData pair0259 pair0996
    996 pair_query0996.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0259 pair0996
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0259 pair0996
      3 64 16 60 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0259.permutations pair_query0996.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0259 pair0996
        259 996 146 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0259 pair_query0996
        holo_map146 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 16 60 64
        130 2 1 7 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0217 ordered_query4084
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 60 16 64
        16 1 3 7 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0261 ordered_query1136
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 16 60 3
        16 1 17 13 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4304 ordered_query4023
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0693 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 60 16 3
        130 2 16 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4348 ordered_query1075
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0458 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0259_1045 :
    rowColumnCheck integerGrams directData pair0259 1045 = true := by
  apply row_decoded_column integerGrams directData pair0259 pair1045
    1045 pair_query1045.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0259 pair1045
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0259 pair1045
      3 64 17 59 0
      0 0 0 0
      pair_query0259.permutations pair_query1045.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0259 pair1045
        259 1045 146 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0259 pair_query1045
        holo_map146 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 17 59 64
        138 2 9 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0218 ordered_query4017
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 59 17 64
        24 2 9 5 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0260 ordered_query1203
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0257 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 17 59 3
        24 2 14 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4305 ordered_query3956
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0410 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 59 17 3
        138 2 16 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4347 ordered_query1142
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0466 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0259_1093 :
    rowColumnCheck integerGrams directData pair0259 1093 = true := by
  apply row_decoded_column integerGrams directData pair0259 pair1093
    1093 pair_query1093.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0259 pair1093
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0259 pair1093
      3 64 18 58 0
      0 0 0 0
      pair_query0259.permutations pair_query1093.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0259 pair1093
        259 1093 146 3 0 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0259 pair_query1093
        holo_map146 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 18 58 64
        10 2 9 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0219 ordered_query3950
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 58 18 64
        152 2 9 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0259 ordered_query1270
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0257 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 18 58 3
        152 2 14 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4306 ordered_query3889
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0410 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 58 18 3
        10 2 16 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4346 ordered_query1209
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0466 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0259_1140 :
    rowColumnCheck integerGrams directData pair0259 1140 = true := by
  apply row_decoded_column integerGrams directData pair0259 pair1140
    1140 pair_query1140.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0259 pair1140
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0259 pair1140
      3 64 19 57 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0259.permutations pair_query1140.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0259 pair1140
        259 1140 146 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0259 pair_query1140
        holo_map146 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 19 57 64
        2 1 3 9 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0220 ordered_query3883
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 57 19 64
        144 2 1 5 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0258 ordered_query1337
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 19 57 3
        144 2 14 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4307 ordered_query3822
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0402 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 57 19 3
        2 1 19 13 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4345 ordered_query1276
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0773 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0259_1457 :
    rowColumnCheck integerGrams directData pair0259 1457 = true := by
  apply row_decoded_column integerGrams directData pair0259 pair1457
    1457 pair_query1457.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0259 pair1457
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0259 pair1457
      3 64 26 66 0
      0 0 0 0
      pair_query0259.permutations pair_query1457.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0259 pair1457
        259 1457 146 3 0 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0259 pair_query1457
        holo_map146 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 26 66 64
        34 1 3 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0227 ordered_query4486
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 66 26 64
        176 3 0 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0267 ordered_query1806
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 26 66 3
        176 3 13 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4314 ordered_query4425
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 66 26 3
        34 1 29 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4354 ordered_query1745
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1173 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0259_1715 :
    rowColumnCheck integerGrams directData pair0259 1715 = true := by
  apply row_decoded_column integerGrams directData pair0259 pair1715
    1715 pair_query1715.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0259 pair1715
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0259 pair1715
      3 64 33 65 0
      0 0 0 0
      pair_query0259.permutations pair_query1715.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0259 pair1715
        259 1715 146 3 0 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0259 pair_query1715
        holo_map146 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 33 65 64
        32 1 3 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0234 ordered_query4419
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 65 33 64
        178 3 0 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0266 ordered_query2275
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 33 65 3
        178 3 12 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4321 ordered_query4358
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 65 33 3
        32 1 39 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4353 ordered_query2214
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1573 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0259_1914 :
    rowColumnCheck integerGrams directData pair0259 1914 = true := by
  apply row_decoded_column integerGrams directData pair0259 pair1914
    1914 pair_query1914.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0259 pair1914
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0259 pair1914
      3 64 40 54 0
      0 0 0 0
      pair_query0259.permutations pair_query1914.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0259 pair1914
        259 1914 146 3 0 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0259 pair_query1914
        holo_map146 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 40 54 64
        1 1 3 27 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0241 ordered_query3682
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 54 40 64
        147 3 0 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0255 ordered_query2744
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 40 54 3
        147 3 17 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4328 ordered_query3621
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 54 40 3
        1 1 37 13 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4342 ordered_query2683
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1493 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0259_2008 :
    rowColumnCheck integerGrams directData pair0259 2008 = true := by
  apply row_decoded_column integerGrams directData pair0259 pair2008
    2008 pair_query2008.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0259 pair2008
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0259 pair2008
      3 64 44 50 0
      0 0 0 0
      pair_query0259.permutations pair_query2008.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0259 pair2008
        259 2008 146 3 0 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0259 pair_query2008
        holo_map146 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 44 50 64
        131 3 0 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0245 ordered_query3414
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 50 44 64
        17 1 3 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0251 ordered_query3012
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 44 50 3
        17 1 37 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4332 ordered_query3353
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1493 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 50 44 3
        131 3 17 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4338 ordered_query2951
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0260_0260 :
    rowColumnCheck integerGrams directData pair0260 260 = true := by
  apply row_decoded_column integerGrams directData pair0260 pair0260
    260 pair_query0260.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0260 pair0260
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0260 pair0260
      3 65 3 65 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0260.permutations pair_query0260.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0260 pair0260
        260 260 178 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0260 pair_query0260
        holo_map178 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 3 65 65
        0 0 3 65 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0204 ordered_query4420
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 65 3 65
        178 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0266 ordered_query0266
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 3 65 3
        178 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query4358 ordered_query4358
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 65 3 3
        0 0 65 3 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query4420 ordered_query0204
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4358 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0260_1149 :
    rowColumnCheck integerGrams directData pair0260 1149 = true := by
  apply row_decoded_column integerGrams directData pair0260 pair1149
    1149 pair_query1149.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0260 pair1149
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0260 pair1149
      3 65 19 66 0
      0 0 0 0
      pair_query0260.permutations pair_query1149.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0260 pair1149
        260 1149 178 3 0 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0260 pair_query1149
        holo_map178 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 19 66 65
        2 1 3 39 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0220 ordered_query4487
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 66 19 65
        176 3 0 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0267 ordered_query1338
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 19 66 3
        176 3 12 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4374 ordered_query4425
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 66 19 3
        2 1 29 13 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4421 ordered_query1276
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1173 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0260_1325 :
    rowColumnCheck integerGrams directData pair0260 1325 = true := by
  apply row_decoded_column integerGrams directData pair0260 pair1325
    1325 pair_query1325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0260 pair1325
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0260 pair1325
      3 65 23 60 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0260.permutations pair_query1325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0260 pair1325
        260 1325 178 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0260 pair_query1325
        holo_map178 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 23 60 65
        162 2 1 7 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0224 ordered_query4085
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 60 23 65
        16 1 3 8 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0261 ordered_query1606
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0128 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 23 60 3
        16 1 18 13 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4378 ordered_query4023
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0733 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 60 23 3
        162 2 16 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4415 ordered_query1544
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0458 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0260_1367 :
    rowColumnCheck integerGrams directData pair0260 1367 = true := by
  apply row_decoded_column integerGrams directData pair0260 pair1367
    1367 pair_query1367.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0260 pair1367
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0260 pair1367
      3 65 24 59 0
      0 0 0 0
      pair_query0260.permutations pair_query1367.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0260 pair1367
        260 1367 178 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0260 pair_query1367
        holo_map178 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 24 59 65
        170 2 9 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0225 ordered_query4018
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 59 24 65
        24 2 9 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0260 ordered_query1673
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 24 59 3
        24 2 15 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4379 ordered_query3956
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0438 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 59 24 3
        170 2 16 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4414 ordered_query1611
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0466 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0260_1408 :
    rowColumnCheck integerGrams directData pair0260 1408 = true := by
  apply row_decoded_column integerGrams directData pair0260 pair1408
    1408 pair_query1408.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0260 pair1408
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0260 pair1408
      3 65 25 58 0
      0 0 0 0
      pair_query0260.permutations pair_query1408.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0260 pair1408
        260 1408 178 3 0 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0260 pair_query1408
        holo_map178 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 25 58 65
        42 2 9 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0226 ordered_query3951
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 58 25 65
        152 2 9 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0259 ordered_query1740
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 25 58 3
        152 2 15 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4380 ordered_query3889
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0438 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 58 25 3
        42 2 16 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4413 ordered_query1678
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0466 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0260_1448 :
    rowColumnCheck integerGrams directData pair0260 1448 = true := by
  apply row_decoded_column integerGrams directData pair0260 pair1448
    1448 pair_query1448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0260 pair1448
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0260 pair1448
      3 65 26 57 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0260.permutations pair_query1448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0260 pair1448
        260 1448 178 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0260 pair_query1448
        holo_map178 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 26 57 65
        34 1 3 9 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0227 ordered_query3884
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 57 26 65
        144 2 1 6 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0258 ordered_query1807
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 26 57 3
        144 2 15 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4381 ordered_query3822
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0430 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 57 26 3
        34 1 19 13 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4412 ordered_query1745
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0773 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0260_1714 :
    rowColumnCheck integerGrams directData pair0260 1714 = true := by
  apply row_decoded_column integerGrams directData pair0260 pair1714
    1714 pair_query1714.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0260 pair1714
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0260 pair1714
      3 65 33 64 0
      0 0 0 0
      pair_query0260.permutations pair_query1714.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0260 pair1714
        260 1714 178 3 0 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0260 pair_query1714
        holo_map178 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 33 64 65
        32 1 3 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0234 ordered_query4353
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 64 33 65
        146 3 0 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0265 ordered_query2276
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 33 64 3
        146 3 12 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4388 ordered_query4291
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 64 33 3
        32 1 29 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4419 ordered_query2214
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1173 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0260_1915 :
    rowColumnCheck integerGrams directData pair0260 1915 = true := by
  apply row_decoded_column integerGrams directData pair0260 pair1915
    1915 pair_query1915.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0260 pair1915
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0260 pair1915
      3 65 40 55 0
      0 0 0 0
      pair_query0260.permutations pair_query1915.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0260 pair1915
        260 1915 178 3 0 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0260 pair_query1915
        holo_map178 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 40 55 65
        1 1 3 28 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0241 ordered_query3750
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 55 40 65
        179 3 0 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0256 ordered_query2745
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 40 55 3
        179 3 17 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4395 ordered_query3688
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 55 40 3
        1 1 38 13 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4410 ordered_query2683
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1533 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0260_2030 :
    rowColumnCheck integerGrams directData pair0260 2030 = true := by
  apply row_decoded_column integerGrams directData pair0260 pair2030
    2030 pair_query2030.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0260 pair2030
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0260 pair2030
      3 65 45 50 0
      0 0 0 0
      pair_query0260.permutations pair_query2030.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0260 pair2030
        260 2030 178 3 0 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0260 pair_query2030
        holo_map178 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 45 50 65
        163 3 0 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0246 ordered_query3415
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 50 45 65
        17 1 3 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0251 ordered_query3080
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 45 50 3
        17 1 38 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4400 ordered_query3353
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1533 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 50 45 3
        163 3 17 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4405 ordered_query3018
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0261_0261 :
    rowColumnCheck integerGrams directData pair0261 261 = true := by
  apply row_decoded_column integerGrams directData pair0261 pair0261
    261 pair_query0261.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0261 pair0261
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0261 pair0261
      3 66 3 66 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0261.permutations pair_query0261.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0261 pair0261
        261 261 176 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0261 pair_query0261
        holo_map176 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 3 66 66
        0 0 3 66 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0204 ordered_query4488
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0267 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 66 3 66
        176 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0267 ordered_query0267
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 3 66 3
        176 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query4425 ordered_query4425
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 66 3 3
        0 0 66 3 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query4488 ordered_query0204
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4425 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0261_1148 :
    rowColumnCheck integerGrams directData pair0261 1148 = true := by
  apply row_decoded_column integerGrams directData pair0261 pair1148
    1148 pair_query1148.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0261 pair1148
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0261 pair1148
      3 66 19 65 0
      0 0 0 0
      pair_query0261.permutations pair_query1148.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0261 pair1148
        261 1148 176 3 0 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0261 pair_query1148
        holo_map176 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 19 65 66
        2 1 3 29 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0220 ordered_query4421
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 65 19 66
        178 3 0 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0266 ordered_query1339
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 19 65 3
        178 3 13 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4441 ordered_query4358
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 65 19 3
        2 1 39 13 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4487 ordered_query1276
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1573 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0261_1455 :
    rowColumnCheck integerGrams directData pair0261 1455 = true := by
  apply row_decoded_column integerGrams directData pair0261 pair1455
    1455 pair_query1455.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0261 pair1455
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0261 pair1455
      3 66 26 64 0
      0 0 0 0
      pair_query0261.permutations pair_query1455.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0261 pair1455
        261 1455 176 3 0 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0261 pair_query1455
        holo_map176 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 26 64 66
        34 1 3 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0227 ordered_query4354
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 64 26 66
        146 3 0 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0265 ordered_query1808
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 26 64 3
        146 3 13 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4448 ordered_query4291
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 64 26 3
        34 1 39 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4486 ordered_query1745
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1573 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0261_1605 :
    rowColumnCheck integerGrams directData pair0261 1605 = true := by
  apply row_decoded_column integerGrams directData pair0261 pair1605
    1605 pair_query1605.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0261 pair1605
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0261 pair1605
      3 66 30 60 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0261.permutations pair_query1605.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0261 pair1605
        261 1605 176 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0261 pair_query1605
        holo_map176 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 30 60 66
        160 2 1 7 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0231 ordered_query4086
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 60 30 66
        16 1 3 9 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0261 ordered_query2076
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 30 60 3
        16 1 19 13 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4452 ordered_query4023
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0773 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 60 30 3
        160 2 16 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4482 ordered_query2013
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0458 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0261_1640 :
    rowColumnCheck integerGrams directData pair0261 1640 = true := by
  apply row_decoded_column integerGrams directData pair0261 pair1640
    1640 pair_query1640.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0261 pair1640
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0261 pair1640
      3 66 31 59 0
      0 0 0 0
      pair_query0261.permutations pair_query1640.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0261 pair1640
        261 1640 176 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0261 pair_query1640
        holo_map176 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 31 59 66
        168 2 9 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0232 ordered_query4019
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 59 31 66
        24 2 9 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0260 ordered_query2143
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 31 59 3
        24 2 16 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4453 ordered_query3956
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0466 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 59 31 3
        168 2 16 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4481 ordered_query2080
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0466 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0261_1674 :
    rowColumnCheck integerGrams directData pair0261 1674 = true := by
  apply row_decoded_column integerGrams directData pair0261 pair1674
    1674 pair_query1674.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0261 pair1674
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0261 pair1674
      3 66 32 58 0
      0 0 0 0
      pair_query0261.permutations pair_query1674.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0261 pair1674
        261 1674 176 3 0 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0261 pair_query1674
        holo_map176 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 32 58 66
        40 2 9 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0233 ordered_query3952
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 58 32 66
        152 2 9 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0259 ordered_query2210
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 32 58 3
        152 2 16 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4454 ordered_query3889
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0466 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 58 32 3
        40 2 16 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4480 ordered_query2147
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0466 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0261_1707 :
    rowColumnCheck integerGrams directData pair0261 1707 = true := by
  apply row_decoded_column integerGrams directData pair0261 pair1707
    1707 pair_query1707.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0261 pair1707
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0261 pair1707
      3 66 33 57 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0261.permutations pair_query1707.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0261 pair1707
        261 1707 176 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0261 pair_query1707
        holo_map176 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 33 57 66
        32 1 3 9 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0234 ordered_query3885
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 57 33 66
        144 2 1 7 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0258 ordered_query2277
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 33 57 3
        144 2 16 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4455 ordered_query3822
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0458 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 57 33 3
        32 1 19 13 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4479 ordered_query2214
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0773 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0261_1916 :
    rowColumnCheck integerGrams directData pair0261 1916 = true := by
  apply row_decoded_column integerGrams directData pair0261 pair1916
    1916 pair_query1916.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0261 pair1916
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0261 pair1916
      3 66 40 56 0
      0 0 0 0
      pair_query0261.permutations pair_query1916.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0261 pair1916
        261 1916 176 3 0 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0261 pair_query1916
        holo_map176 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 40 56 66
        1 1 3 29 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0241 ordered_query3818
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 56 40 66
        177 3 0 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0257 ordered_query2746
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 40 56 3
        177 3 17 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4462 ordered_query3755
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 56 40 3
        1 1 39 13 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4478 ordered_query2683
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1573 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0261_2051 :
    rowColumnCheck integerGrams directData pair0261 2051 = true := by
  apply row_decoded_column integerGrams directData pair0261 pair2051
    2051 pair_query2051.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0261 pair2051
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0261 pair2051
      3 66 46 50 0
      0 0 0 0
      pair_query0261.permutations pair_query2051.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0261 pair2051
        261 2051 176 3 0 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0261 pair_query2051
        holo_map176 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 46 50 66
        161 3 0 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0247 ordered_query3416
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 50 46 66
        17 1 3 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0251 ordered_query3148
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 46 50 3
        17 1 39 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4468 ordered_query3353
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1573 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 50 46 3
        161 3 17 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4472 ordered_query3085
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
