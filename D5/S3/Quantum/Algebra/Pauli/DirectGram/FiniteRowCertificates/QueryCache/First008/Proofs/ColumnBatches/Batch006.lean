/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First008/Proofs/ColumnBatches/Batch006
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First008/Proofs/ColumnBatches/Batch006.coefficient_0536_0761
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Entries009Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Entries010Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Entries013Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Entries034Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0536_0761 :
    rowColumnCheck integerGrams directData pair0536 761 = true :=
  row_decoded_column integerGrams directData pair0536 pair0761 761 pair_query0761.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0536 pair0761 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0536 pair0761 8 36 12 35 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0536.permutations
    pair_query0761.permutations (row_hnum_of_cached_queries integerGrams directData pair0536 pair0761 536 761 36 2 8 9 14 1 1 (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2 pair_query0536
    pair_query0761 holo_map036 holo_dim2 holo_nums2 entry_holo2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 12 35 36 4 1 20 26 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325)
    IntegerQuarticData.mixed1 ordered_query0548 ordered_query2381 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0826 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    35 12 36 32 1 5 6 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0571 ordered_query0840 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 12 35 8 32 1 16 15 40 1 1 56544334180757666293273558335 56544334180757666293273558335
    IntegerQuarticData.mixed1 ordered_query2424 ordered_query2353 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0655 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 36 35 12 8 4 1 36 30 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query2447 ordered_query0812 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1470 (by decide +kernel) )) scalar030_02)

theorem coefficient_0536_0963 :
    rowColumnCheck integerGrams directData pair0536 963 = true :=
  row_decoded_column integerGrams directData pair0536 pair0963 963 pair_query0963.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0536 pair0963 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0536
    pair0963 8 36 16 27 (-181455657647865285794310501300) 8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730 pair_query0536.permutations pair_query0963.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0536 pair0963 536 963 36 2 8 11 14 1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0536 pair_query0963 holo_map036
    holo_dim2 holo_nums2 entry_holo2_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 16 27 36 70 2 1 22 28 1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
    ordered_query0552 ordered_query1845 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 27 16 36 98 2 8 20 28 (-1)
    (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query0563 ordered_query1108 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0244
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 16 27 8 98 2 25 19 28 (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query2428 ordered_query1817
    mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0719 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 27 16 8 70 2 27 10 28 (-1) 1 (-8754044484232528676503037730)
    8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query2439 ordered_query1080 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0766 (by decide +kernel) )) scalar047_01)

theorem coefficient_0536_1153 :
    rowColumnCheck integerGrams directData pair0536 1153 = true :=
  row_decoded_column integerGrams directData pair0536 pair1153 1153 pair_query1153.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0536 pair1153 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0536 pair1153 8 36 20 23 181455657647865285794310501300 (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675) pair_query0536.permutations
    pair_query1153.permutations (row_hnum_of_cached_queries integerGrams directData pair0536 pair1153 536 1153 36 2 8 10 14 1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0536
    pair_query1153 holo_map036 holo_dim2 holo_nums2 entry_holo2_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 20 23 36 66 2 8 20 28 (-1) 1 34243527198477718498674462165 (-34243527198477718498674462165)
    IntegerQuarticData.mixed2 ordered_query0556 ordered_query1577 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    23 20 36 102 2 1 22 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0559 ordered_query1376 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 20 23 8 102 2 27 10 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query2432
    ordered_query1549 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0766 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 23 20 8 66 2 25 19 28 1 (-1)
    34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2 ordered_query2435 ordered_query1348 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0719
    (by decide +kernel) )) scalar030_00)

theorem coefficient_0536_1205 :
    rowColumnCheck integerGrams directData pair0536 1205 = true :=
  row_decoded_column integerGrams directData pair0536 pair1205 1205 pair_query1205.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0536 pair1205 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0536 pair1205 8 36 21 29 0 0 0 0 0 pair_query0536.permutations pair_query1205.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0536 pair1205 536 1205 36 2 8 13 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0536 pair_query1205 holo_map036 holo_dim2 holo_nums2 entry_holo2_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    21 29 36 2 1 5 26 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0557 ordered_query1979 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0226 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 29 21 36 38 2 8 22 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0565 ordered_query1443 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0246 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 21 29 8 38 2 27 19 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2433 ordered_query1951 mixed_map038 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0775 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 29 21 8 2 1 36 15 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2441 ordered_query1415
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1455 (by decide +kernel) )) scalar065_10)

theorem coefficient_0536_1249 :
    rowColumnCheck integerGrams directData pair0536 1249 = true :=
  row_decoded_column integerGrams directData pair0536 pair1249 1249 pair_query1249.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0536 pair1249 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0536 pair1249 8 36 22 28 0 0 0 0 0 pair_query0536.permutations pair_query1249.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0536 pair1249 536 1249 36 2 8 12 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0536 pair_query1249 holo_map036 holo_dim2 holo_nums2 entry_holo2_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    22 28 36 6 2 8 22 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0558 ordered_query1912 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0246 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 28 22 36 34 1 5 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0564 ordered_query1510 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 22 28 8 34 1 36 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2434 ordered_query1884
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1455 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 28 22 8 6 2 27 19 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2440 ordered_query1482 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0775 (by decide +kernel) )) scalar065_10)

theorem coefficient_0536_1932 :
    rowColumnCheck integerGrams directData pair0536 1932 = true :=
  row_decoded_column integerGrams directData pair0536 pair1932 1932 pair_query1932.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0536 pair1932 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0536 pair1932 8 36 41 46 0 0 0 0 0 pair_query0536.permutations pair_query1932.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0536 pair1932 536 1932 36 2 8 5 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0536 pair_query1932 holo_map036 holo_dim2 holo_nums2 entry_holo2_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 41
    46 36 65 2 8 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0577 ordered_query3118 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0240 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 46 41 36 101 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0582 ordered_query2783 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 41 46 8 101 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2453 ordered_query3090
    First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 46 41 8 65 2 7 19 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2458 ordered_query2755 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0215 (by decide +kernel) )) scalar065_10)

theorem coefficient_0536_2147 :
    rowColumnCheck integerGrams directData pair0536 2147 = true :=
  row_decoded_column integerGrams directData pair0536 pair2147 2147 pair_query2147.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0536 pair2147 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0536 pair2147 8 36 51 56 0 0 0 0 0 pair_query0536.permutations pair_query2147.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0536 pair2147 536 2147 36 2 8 6 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0536 pair_query2147 holo_map036 holo_dim2 holo_nums2 entry_holo2_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 51
    56 36 81 2 8 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0587 ordered_query3788 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0240 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 56 51 36 117 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0592 ordered_query3453 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 51 56 8 117 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2463 ordered_query3760
    First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 56 51 8 81 2 7 19 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2468 ordered_query3425 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0215 (by decide +kernel) )) scalar065_10)

theorem coefficient_0536_2262 :
    rowColumnCheck integerGrams directData pair0536 2262 = true :=
  row_decoded_column integerGrams directData pair0536 pair2262 2262 pair_query2262.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0536 pair2262 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0536 pair2262 8 36 61 66 0 0 0 0 0 pair_query0536.permutations pair_query2262.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0536 pair2262 536 2262 36 2 8 7 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0536 pair_query2262 holo_map036 holo_dim2 holo_nums2 entry_holo2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 61
    66 36 80 2 8 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0597 ordered_query4458 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0240 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 66 61 36 116 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0602 ordered_query4123 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 61 66 8 116 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2473 ordered_query4430
    First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 66 61 8 80 2 7 19 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2478 ordered_query4095 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0215 (by decide +kernel) )) scalar065_10)

theorem coefficient_0537_0042 :
    rowColumnCheck integerGrams directData pair0537 42 = true :=
  row_decoded_column integerGrams directData pair0537 pair0042 42 pair_query0042.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0537 pair0042 23865452385123749400000000000 0 4 (67398836537597635182308316120 +
    ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0537 pair0042 8 37 0 42 67398836537597635182308316120 (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110) pair_query0537.permutations
    pair_query0042.permutations (row_hnum_of_cached_queries integerGrams directData pair0537 pair0042 537 42 69 2 1 0 14 1 1 67398836537597635182308316120 67398836537597635182308316120 _ _ IntegerQuarticData.holo2 pair_query0537
    pair_query0042 holo_map069 holo_dim2 holo_nums2 entry_holo2_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 0 42 37 68 1 10 17 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query0536 ordered_query2851 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0417 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    42 0 37 1 1 5 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query0578 ordered_query0037 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 0 42 8 1 1 10 15 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query2479 ordered_query2822 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0415 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 37 42 0 8 68 1 7 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query2521 ordered_query0008 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0280 (by decide +kernel) )) scalar030_05)

theorem coefficient_0537_0301 :
    rowColumnCheck integerGrams directData pair0537 301 = true :=
  row_decoded_column integerGrams directData pair0537 pair0301 301 pair_query0301.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0537 pair0301 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0537 pair0301 8 37 4 43 0 0 0 0 0 pair_query0537.permutations pair_query0301.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0537 pair0301 537 301 69 2 1 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0537 pair_query0301 holo_map069 holo_dim2 holo_nums2 entry_holo2_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 4
    43 37 64 1 20 17 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0540 ordered_query2918 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0817 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 43 4 37 5 2 8 1 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0579 ordered_query0305 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 4 43 8 5 2 10 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2483 ordered_query2889 mixed_map005 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 43 4 8 64 1 7 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2522 ordered_query0276 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0310 (by decide +kernel) )) scalar065_10)

theorem coefficient_0537_0537 :
    rowColumnCheck integerGrams directData pair0537 537 = true :=
  row_decoded_column integerGrams directData pair0537 pair0537 537 pair_query0537.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0537 pair0537 23865452385123749400000000000 16 4 (59470379323669476077822786880 +
    (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0537
    pair0537 8 37 8 37 59470379323669476077822786880 47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960 pair_query0537.permutations pair_query0537.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0537 pair0537 537 537 69 2 1 1 14 1 1 59470379323669476077822786880 59470379323669476077822786880 _ _ IntegerQuarticData.holo2 pair_query0537 pair_query0537 holo_map069 holo_dim2
    holo_nums2 entry_holo2_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 8 37 37 0 0 8 37 67 1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query0544
    ordered_query2516 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0573 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 37 8 37 69 2 1 1 28 1
    1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query0573 ordered_query0573 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0029
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 8 37 8 69 2 10 10 28 1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query2487 ordered_query2487 mixed_map069
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0290 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 37 8 8 0 0 37 8 67 1 1 47205546730511225992418442960
    47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query2516 ordered_query0544 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2487 (by decide +kernel) ))
    scalar030_07)

theorem coefficient_0537_0596 :
    rowColumnCheck integerGrams directData pair0537 596 = true :=
  row_decoded_column integerGrams directData pair0537 pair0596 596 pair_query0596.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0537 pair0596 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0537 pair0596 8 37 9 38 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0537.permutations
    pair_query0596.permutations (row_hnum_of_cached_queries integerGrams directData pair0537 pair0596 537 596 69 2 1 2 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0537
    pair_query0596 holo_map069 holo_dim2 holo_nums2 entry_holo2_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 9 38 37 8 1 2 17 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0545 ordered_query2583 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    38 9 37 77 3 1 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0574 ordered_query0640 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 9 38 8 77 3 7 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2488
    ordered_query2554 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 38 9 8 8 1 7 12 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2517 ordered_query0611 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0292
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0537_0654 :
    rowColumnCheck integerGrams directData pair0537 654 = true :=
  row_decoded_column integerGrams directData pair0537 pair0654 654 pair_query0654.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0537 pair0654 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0537 pair0654 8 37 10 39 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0537.permutations
    pair_query0654.permutations (row_hnum_of_cached_queries integerGrams directData pair0537 pair0654 537 654 69 2 1 3 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0537
    pair_query0654 holo_map069 holo_dim2 holo_nums2 entry_holo2_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 10 39 37 136 1 2 17 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0546 ordered_query2650 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    39 10 37 205 3 1 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0575 ordered_query0707 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 10 39 8 205 3 7 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2489
    ordered_query2621 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 39 10 8 136 1 7 12 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2518 ordered_query0678 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0292
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0537_0711 :
    rowColumnCheck integerGrams directData pair0537 711 = true :=
  row_decoded_column integerGrams directData pair0537 pair0711 711 pair_query0711.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0537 pair0711 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0537 pair0711 8 37 11 40 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0537.permutations
    pair_query0711.permutations (row_hnum_of_cached_queries integerGrams directData pair0537 pair0711 537 711 69 2 1 4 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0537
    pair_query0711 holo_map069 holo_dim2 holo_nums2 entry_holo2_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 11 40 37 128 1 2 17 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0547 ordered_query2717 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    40 11 37 197 3 1 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0576 ordered_query0774 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 11 40 8 197 3 7 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2490
    ordered_query2688 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 40 11 8 128 1 7 12 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2519 ordered_query0745 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0292
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0537_0767 :
    rowColumnCheck integerGrams directData pair0537 767 = true :=
  row_decoded_column integerGrams directData pair0537 pair0767 767 pair_query0767.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0537 pair0767 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0537 pair0767 8 37 12 41 0 0 0 0 0 pair_query0537.permutations pair_query0767.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0537 pair0767 537 767 69 2 1 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0537 pair_query0767 holo_map069 holo_dim2 holo_nums2 entry_holo2_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 12
    41 37 4 1 20 17 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0548 ordered_query2784 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0817 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 41 12 37 65 2 8 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0577 ordered_query0841 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0225
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 12 41 8 65 2 10 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2491 ordered_query2755 mixed_map065 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 41 12 8 4 1 7 30 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2520 ordered_query0812 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0310 (by decide +kernel) )) scalar065_10)

theorem coefficient_0537_1220 :
    rowColumnCheck integerGrams directData pair0537 1220 = true :=
  row_decoded_column integerGrams directData pair0537 pair1220 1220 pair_query1220.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0537 pair1220 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0537 pair1220 8 37 21 44 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0537.permutations
    pair_query1220.permutations (row_hnum_of_cached_queries integerGrams directData pair0537 pair1220 537 1220 69 2 1 5 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0537
    pair_query1220 holo_map069 holo_dim2 holo_nums2 entry_holo2_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 21 44 37 2 1 5 17 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0557 ordered_query2985 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0217 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 44 21 37 71 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0580 ordered_query1444 mixed_map071 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 21 44 8 71 3 7 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query2500 ordered_query2956 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37
    44 21 8 2 1 7 15 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2523 ordered_query1415 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0295 (by decide +kernel) )) scalar063_03)

theorem coefficient_0537_1515 :
    rowColumnCheck integerGrams directData pair0537 1515 = true :=
  row_decoded_column integerGrams directData pair0537 pair1515 1515 pair_query1515.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0537 pair1515 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0537 pair1515 8 37 28 45 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0537.permutations
    pair_query1515.permutations (row_hnum_of_cached_queries integerGrams directData pair0537 pair1515 537 1515 69 2 1 6 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0537
    pair_query1515 holo_map069 holo_dim2 holo_nums2 entry_holo2_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 28 45 37 34 1 5 17 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0564 ordered_query3052 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0217 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 45 28 37 103 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0581 ordered_query1913 mixed_map103 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 28 45 8 103 3 7 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query2507 ordered_query3023 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37
    45 28 8 34 1 7 15 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2524 ordered_query1884 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0295 (by decide +kernel) )) scalar063_03)

theorem coefficient_0537_1761 :
    rowColumnCheck integerGrams directData pair0537 1761 = true :=
  row_decoded_column integerGrams directData pair0537 pair1761 1761 pair_query1761.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0537 pair1761 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0537 pair1761 8 37 35 46 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0537.permutations
    pair_query1761.permutations (row_hnum_of_cached_queries integerGrams directData pair0537 pair1761 537 1761 69 2 1 7 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0537
    pair_query1761 holo_map069 holo_dim2 holo_nums2 entry_holo2_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 35 46 37 32 1 5 17 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0571 ordered_query3119 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0217 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 46 35 37 101 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0582 ordered_query2382 First066Data.first066_mixed_map101
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 35 46 8 101 3 7 11 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2514 ordered_query3090 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 46 35 8 32 1 7 15 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2525 ordered_query2353 First066Data.first066_mixed_map032
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0295 (by decide +kernel) )) scalar063_03)

theorem coefficient_0537_2083 :
    rowColumnCheck integerGrams directData pair0537 2083 = true :=
  row_decoded_column integerGrams directData pair0537 pair2083 2083 pair_query2083.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0537 pair2083 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0537 pair2083 8 37 47 62 0 0 0 0 0 pair_query0537.permutations pair_query2083.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0537 pair2083 537 2083 69 2 1 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0537 pair_query2083 holo_map069 holo_dim2 holo_nums2 entry_holo2_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 47
    62 37 85 2 1 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0583 ordered_query4191 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 62 47 37 16 1 5 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0598 ordered_query3186 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0220 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 47 62 8 16 1 30 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2526 ordered_query4162
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1215 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 62 47 8 85 2 20 10 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2541 ordered_query3157 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0570 (by decide +kernel) )) scalar065_10)

theorem coefficient_0537_2154 :
    rowColumnCheck integerGrams directData pair0537 2154 = true :=
  row_decoded_column integerGrams directData pair0537 pair2154 2154 pair_query2154.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0537 pair2154 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0537
    pair2154 8 37 51 63 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query0537.permutations pair_query2154.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0537 pair2154 537 2154 69 2 1 12 14 1 (-1) 48757056057902854962638029692 (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query0537 pair_query2154 holo_map069
    holo_dim2 holo_nums2 entry_holo2_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 51 63 37 81 2 8 25 28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query0587 ordered_query4258 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 63 51 37 20 2 8 21 28 1
    (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0599 ordered_query3454 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 51 63 8 20 2 24 19 28 (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query2530
    ordered_query4229 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0691 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 63 51 8 81 2 20 19 28
    (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query2542 ordered_query3425 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0579
    (by decide +kernel) )) scalar056_00)

theorem coefficient_0537_2163 :
    rowColumnCheck integerGrams directData pair0537 2163 = true :=
  row_decoded_column integerGrams directData pair0537 pair2163 2163 pair_query2163.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0537 pair2163 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0537 pair2163 8 37 52 57 0 0 0 0 0 pair_query0537.permutations pair_query2163.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0537 pair2163 537 2163 69 2 1 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0537 pair_query2163 holo_map069 holo_dim2 holo_nums2 entry_holo2_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 52
    57 37 17 1 5 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0588 ordered_query3856 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0230 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 57 52 37 84 2 1 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0593 ordered_query3521 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 52 57 8 84 2 24 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2531 ordered_query3827
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0682 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 57 52 8 17 1 20 15 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query2536 ordered_query3492 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0815 (by decide +kernel) )) scalar065_10)

theorem coefficient_0537_2181 :
    rowColumnCheck integerGrams directData pair0537 2181 = true :=
  row_decoded_column integerGrams directData pair0537 pair2181 2181 pair_query2181.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0537 pair2181 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0537 pair2181 8 37 53 61 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query0537.permutations
    pair_query2181.permutations (row_hnum_of_cached_queries integerGrams directData pair0537 pair2181 537 2181 69 2 1 13 14 1 (-1) (-48757056057902854962638029692) 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query0537
    pair_query2181 holo_map069 holo_dim2 holo_nums2 entry_holo2_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 53 61 37 21 2 8 25 28 1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query0589 ordered_query4124 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    61 53 37 80 2 8 21 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0597 ordered_query3588 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 53 61 8 80 2 24 19 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query2532 ordered_query4095 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0691 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 37 61 53 8 21 2 20 19 28 (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query2540 ordered_query3559 mixed_map021 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0579 (by decide +kernel) )) scalar056_12)

theorem coefficient_0538_0108 :
    rowColumnCheck integerGrams directData pair0538 108 = true :=
  row_decoded_column integerGrams directData pair0538 pair0108 108 pair_query0108.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0538 pair0108 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0538
    pair0108 8 38 1 42 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0538.permutations pair_query0108.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0538 pair0108 538 108 77 3 1 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0538 pair_query0108 holo_map077
    holo_dim3 holo_nums3 entry_holo3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 1 42 38 76 2 10 14 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0537 ordered_query2852 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0294 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 42 1 38 1 1 5 1 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0578 ordered_query0105 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0201 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 1 42 8 1 1 11 15 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2547
    ordered_query2822 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0455 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 42 1 8 76 2 5 1 28 1
    1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2588 ordered_query0075 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0141
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0538_0363 :
    rowColumnCheck integerGrams directData pair0538 363 = true :=
  row_decoded_column integerGrams directData pair0538 pair0363 363 pair_query0363.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0538 pair0363 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0538 pair0363 8 38 5 43 0 0 0 0 0 pair_query0538.permutations pair_query0363.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0538 pair0363 538 363 77 3 1 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0538 pair_query0363 holo_map077 holo_dim3 holo_nums3 entry_holo3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 5
    43 38 72 2 20 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0541 ordered_query2919 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0574 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 43 5 38 5 2 8 2 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0579 ordered_query0373 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 5 43 8 5 2 11 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2551 ordered_query2889 mixed_map005 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0327 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 43 5 8 72 2 5 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2589 ordered_query0343 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0165 (by decide +kernel) )) scalar065_10)

theorem coefficient_0538_0538 :
    rowColumnCheck integerGrams directData pair0538 538 = true :=
  row_decoded_column integerGrams directData pair0538 pair0538 538 pair_query0538.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0538 pair0538 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0538 pair0538 8 38 8 38 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0538.permutations
    pair_query0538.permutations (row_hnum_of_cached_queries integerGrams directData pair0538 pair0538 538 538 77 3 1 1 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0538
    pair_query0538 holo_map077 holo_dim3 holo_nums3 entry_holo3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 8 38 38 0 0 8 38 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0544 ordered_query2584 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0574 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 38 8 38 77 3 1 1 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0574 ordered_query0574 mixed_map077 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 8 38 8 77 3 8 8 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query2554 ordered_query2554 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38
    38 8 8 0 0 38 8 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query2584 ordered_query0544 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2554 (by decide +kernel) )) scalar030_06)

theorem coefficient_0538_0595 :
    rowColumnCheck integerGrams directData pair0538 595 = true :=
  row_decoded_column integerGrams directData pair0538 pair0595 595 pair_query0595.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0538 pair0595 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0538
    pair0595 8 38 9 37 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0538.permutations pair_query0595.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0538 pair0595 538 595 77 3 1 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0538 pair_query0595 holo_map077
    holo_dim3 holo_nums3 entry_holo3_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 9 37 38 8 1 2 7 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0545
    ordered_query2517 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 37 9 38 69 2 1 2 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0573 ordered_query0641 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0030 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 38 9 37 8 69 2 11 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2555 ordered_query2487 mixed_map069
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 37 9 8 8 1 17 12 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2583 ordered_query0611 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0692 (by decide +kernel) )) scalar030_03)

theorem coefficient_0538_0655 :
    rowColumnCheck integerGrams directData pair0538 655 = true :=
  row_decoded_column integerGrams directData pair0538 pair0655 655 pair_query0655.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0538 pair0655 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0538 pair0655 8 38 10 40 0 0 0 0 0 pair_query0538.permutations pair_query0655.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0538 pair0655 538 655 77 3 1 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0538 pair_query0655 holo_map077 holo_dim3 holo_nums3 entry_holo3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 10 40
    38 136 1 2 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0546 ordered_query2718 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0117 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 40 10 38 197 3 1 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0576 ordered_query0708 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 10 40 8 197 3 10 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2556 ordered_query2688 mixed_map197 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 40 10 8 136 1 27 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2586 ordered_query0678
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1092 (by decide +kernel) )) scalar065_10)

theorem coefficient_0538_0710 :
    rowColumnCheck integerGrams directData pair0538 710 = true :=
  row_decoded_column integerGrams directData pair0538 pair0710 710 pair_query0710.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0538 pair0710 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0538 pair0710 8 38 11 39 0 0 0 0 0 pair_query0538.permutations pair_query0710.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0538 pair0710 538 710 77 3 1 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0538 pair_query0710 holo_map077 holo_dim3 holo_nums3 entry_holo3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 11 39
    38 128 1 2 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0547 ordered_query2651 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0107 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 39 11 38 205 3 1 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0575 ordered_query0775 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 11 39 8 205 3 9 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2557 ordered_query2621 mixed_map205 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 39 11 8 128 1 37 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2585 ordered_query0745
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1492 (by decide +kernel) )) scalar065_10)

theorem coefficient_0538_0821 :
    rowColumnCheck integerGrams directData pair0538 821 = true :=
  row_decoded_column integerGrams directData pair0538 pair0821 821 pair_query0821.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0538 pair0821 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0538 pair0821 8 38 13 41 0 0 0 0 0 pair_query0538.permutations pair_query0821.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0538 pair0821 538 821 77 3 1 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0538 pair_query0821 holo_map077 holo_dim3 holo_nums3 entry_holo3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 13
    41 38 12 2 20 14 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0549 ordered_query2785 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0574 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 41 13 38 65 2 8 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0577 ordered_query0909 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 13 41 8 65 2 11 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2559 ordered_query2755 mixed_map065 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0327 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 41 13 8 12 2 5 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2587 ordered_query0879 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0165 (by decide +kernel) )) scalar065_10)

theorem coefficient_0538_2102 :
    rowColumnCheck integerGrams directData pair0538 2102 = true :=
  row_decoded_column integerGrams directData pair0538 pair2102 2102 pair_query2102.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0538 pair2102 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0538 pair2102 8 38 48 62 0 0 0 0 0 pair_query0538.permutations pair_query2102.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0538 pair2102 538 2102 77 3 1 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0538 pair_query2102 holo_map077 holo_dim3 holo_nums3 entry_holo3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 48 62
    38 93 3 1 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0584 ordered_query4192 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0035 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 62 48 38 16 1 5 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0598 ordered_query3254 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0221 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 48 62 8 16 1 31 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2594 ordered_query4162 First066Data.first066_mixed_map016
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1255 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 62 48 8 93 3 14 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3
    ordered_query2608 ordered_query3224 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0260 (by decide +kernel) )) scalar065_10)

theorem coefficient_0538_2164 :
    rowColumnCheck integerGrams directData pair0538 2164 = true :=
  row_decoded_column integerGrams directData pair0538 pair2164 2164 pair_query2164.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0538 pair2164 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0538 pair2164 8 38 52 58 0 0 0 0 0 pair_query0538.permutations pair_query2164.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0538 pair2164 538 2164 77 3 1 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0538 pair_query2164 holo_map077 holo_dim3 holo_nums3 entry_holo3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 52 58
    38 17 1 5 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0588 ordered_query3924 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0231 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 58 52 38 92 3 1 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0594 ordered_query3522 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 52 58 8 92 3 16 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2598 ordered_query3894 mixed_map092 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 58 52 8 17 1 21 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2604 ordered_query3492
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0855 (by decide +kernel) )) scalar065_10)

theorem coefficient_0539_0173 :
    rowColumnCheck integerGrams directData pair0539 173 = true :=
  row_decoded_column integerGrams directData pair0539 pair0173 173 pair_query0173.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0539 pair0173 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0539
    pair0173 8 39 2 42 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0539.permutations pair_query0173.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0539 pair0173 539 173 205 3 1 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0539 pair_query0173 holo_map205
    holo_dim3 holo_nums3 entry_holo3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 2 42 39 204 2 10 14 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0538 ordered_query2853 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0294 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 42 2 39 1 1 5 2 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0578 ordered_query0173 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0202 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 2 42 8 1 1 12 15 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2615
    ordered_query2822 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0495 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 42 2 8 204 2 5 1 28 1
    1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2655 ordered_query0142 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0141
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0539_0424 :
    rowColumnCheck integerGrams directData pair0539 424 = true :=
  row_decoded_column integerGrams directData pair0539 pair0424 424 pair_query0424.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0539 pair0424 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0539 pair0424 8 39 6 43 0 0 0 0 0 pair_query0539.permutations pair_query0424.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0539 pair0424 539 424 205 3 1 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0539 pair_query0424 holo_map205 holo_dim3 holo_nums3 entry_holo3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 6
    43 39 200 2 20 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0542 ordered_query2920 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0574 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 43 6 39 5 2 8 3 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0579 ordered_query0441 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 6 43 8 5 2 12 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2619 ordered_query2889 mixed_map005 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0355 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 43 6 8 200 2 5 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2656 ordered_query0410 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0165 (by decide +kernel) )) scalar065_10)

theorem coefficient_0539_0539 :
    rowColumnCheck integerGrams directData pair0539 539 = true :=
  row_decoded_column integerGrams directData pair0539 pair0539 539 pair_query0539.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0539 pair0539 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0539 pair0539 8 39 8 39 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0539.permutations
    pair_query0539.permutations (row_hnum_of_cached_queries integerGrams directData pair0539 pair0539 539 539 205 3 1 1 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0539
    pair_query0539 holo_map205 holo_dim3 holo_nums3 entry_holo3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 8 39 39 0 0 8 39 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0544 ordered_query2652 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0575 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 39 8 39 205 3 1 1 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0575 ordered_query0575 mixed_map205 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 8 39 8 205 3 8 8 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query2621 ordered_query2621 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39
    39 8 8 0 0 39 8 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query2652 ordered_query0544 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2621 (by decide +kernel) )) scalar030_06)

theorem coefficient_0539_0598 :
    rowColumnCheck integerGrams directData pair0539 598 = true :=
  row_decoded_column integerGrams directData pair0539 pair0598 598 pair_query0598.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0539 pair0598 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0539 pair0598 8 39 9 40 0 0 0 0 0 pair_query0539.permutations pair_query0598.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0539 pair0598 539 598 205 3 1 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0539 pair_query0598 holo_map205 holo_dim3 holo_nums3 entry_holo3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 9
    40 39 8 1 2 37 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0545 ordered_query2719 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0117 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 40 9 39 197 3 1 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0576 ordered_query0642 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0022
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 9 40 8 197 3 9 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2622 ordered_query2688 mixed_map197 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 40 9 8 8 1 27 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2653 ordered_query0611 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1092 (by decide +kernel) )) scalar065_10)

theorem coefficient_0539_0652 :
    rowColumnCheck integerGrams directData pair0539 652 = true :=
  row_decoded_column integerGrams directData pair0539 pair0652 652 pair_query0652.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0539 pair0652 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0539
    pair0652 8 39 10 37 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0539.permutations pair_query0652.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0539 pair0652 539 652 205 3 1 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0539 pair_query0652 holo_map205
    holo_dim3 holo_nums3 entry_holo3_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 10 37 39 136 1 2 7 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0546 ordered_query2518 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 37 10 39 69 2 1 3 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0573 ordered_query0709 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0031 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 39 10 37 8 69 2 12 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2623 ordered_query2487 mixed_map069
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0346 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 37 10 8 136 1 17 12 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2650 ordered_query0678 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0692 (by decide +kernel) )) scalar030_03)

theorem coefficient_0539_0709 :
    rowColumnCheck integerGrams directData pair0539 709 = true :=
  row_decoded_column integerGrams directData pair0539 pair0709 709 pair_query0709.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0539 pair0709 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0539 pair0709 8 39 11 38 0 0 0 0 0 pair_query0539.permutations pair_query0709.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0539 pair0709 539 709 205 3 1 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0539 pair_query0709 holo_map205 holo_dim3 holo_nums3 entry_holo3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 11
    38 39 128 1 2 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0547 ordered_query2585 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0117 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 38 11 39 77 3 1 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0574 ordered_query0776 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 11 38 8 77 3 9 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2624 ordered_query2554 mixed_map077 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 38 11 8 128 1 27 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2651 ordered_query0745
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1092 (by decide +kernel) )) scalar065_10)

theorem coefficient_0539_0874 :
    rowColumnCheck integerGrams directData pair0539 874 = true :=
  row_decoded_column integerGrams directData pair0539 pair0874 874 pair_query0874.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0539 pair0874 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0539 pair0874 8 39 14 41 0 0 0 0 0 pair_query0539.permutations pair_query0874.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0539 pair0874 539 874 205 3 1 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0539 pair_query0874 holo_map205 holo_dim3 holo_nums3 entry_holo3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 14
    41 39 140 2 20 14 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0550 ordered_query2786 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0574 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 41 14 39 65 2 8 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0577 ordered_query0977 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 14 41 8 65 2 12 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2627 ordered_query2755 mixed_map065 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0355 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 41 14 8 140 2 5 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2654 ordered_query0946 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0165 (by decide +kernel) )) scalar065_10)

theorem coefficient_0539_2120 :
    rowColumnCheck integerGrams directData pair0539 2120 = true :=
  row_decoded_column integerGrams directData pair0539 pair2120 2120 pair_query2120.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0539 pair2120 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0539 pair2120 8 39 49 62 0 0 0 0 0 pair_query0539.permutations pair_query2120.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0539 pair2120 539 2120 205 3 1 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0539 pair_query2120 holo_map205 holo_dim3 holo_nums3 entry_holo3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 49
    62 39 221 3 1 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0585 ordered_query4193 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0035 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 62 49 39 16 1 5 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0598 ordered_query3322 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0222 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 49 62 8 16 1 32 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2662 ordered_query4162
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 62 49 8 221 3 14 8 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2675 ordered_query3291 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0260 (by decide +kernel) )) scalar065_10)

theorem coefficient_0539_2165 :
    rowColumnCheck integerGrams directData pair0539 2165 = true :=
  row_decoded_column integerGrams directData pair0539 pair2165 2165 pair_query2165.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0539 pair2165 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0539 pair2165 8 39 52 59 0 0 0 0 0 pair_query0539.permutations pair_query2165.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0539 pair2165 539 2165 205 3 1 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0539 pair_query2165 holo_map205 holo_dim3 holo_nums3 entry_holo3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 52
    59 39 17 1 5 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0588 ordered_query3992 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0232 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 59 52 39 220 3 1 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0595 ordered_query3523 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 52 59 8 220 3 16 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2665 ordered_query3961 mixed_map220 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 59 52 8 17 1 22 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2672 ordered_query3492
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0895 (by decide +kernel) )) scalar065_10)

theorem coefficient_0540_0237 :
    rowColumnCheck integerGrams directData pair0540 237 = true :=
  row_decoded_column integerGrams directData pair0540 pair0237 237 pair_query0237.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0540 pair0237 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0540
    pair0237 8 40 3 42 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0540.permutations pair_query0237.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0540 pair0237 540 237 197 3 1 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0540 pair_query0237 holo_map197
    holo_dim3 holo_nums3 entry_holo3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 3 42 40 196 2 10 14 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0539 ordered_query2854 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0294 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 42 3 40 1 1 5 3 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0578 ordered_query0241 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0203 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 3 42 8 1 1 13 15 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2683
    ordered_query2822 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0535 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 42 3 8 196 2 5 1 28 1
    1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2722 ordered_query0209 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0141
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0540_0484 :
    rowColumnCheck integerGrams directData pair0540 484 = true :=
  row_decoded_column integerGrams directData pair0540 pair0484 484 pair_query0484.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0540 pair0484 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0540 pair0484 8 40 7 43 0 0 0 0 0 pair_query0540.permutations pair_query0484.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0540 pair0484 540 484 197 3 1 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0540 pair_query0484 holo_map197 holo_dim3 holo_nums3 entry_holo3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 7
    43 40 192 2 20 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0543 ordered_query2921 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0574 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 43 7 40 5 2 8 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0579 ordered_query0509 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 7 43 8 5 2 13 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2687 ordered_query2889 mixed_map005 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0383 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 43 7 8 192 2 5 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2723 ordered_query0477 mixed_map192
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0165 (by decide +kernel) )) scalar065_10)

theorem coefficient_0540_0540 :
    rowColumnCheck integerGrams directData pair0540 540 = true :=
  row_decoded_column integerGrams directData pair0540 pair0540 540 pair_query0540.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0540 pair0540 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0540 pair0540 8 40 8 40 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0540.permutations
    pair_query0540.permutations (row_hnum_of_cached_queries integerGrams directData pair0540 pair0540 540 540 197 3 1 1 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0540
    pair_query0540 holo_map197 holo_dim3 holo_nums3 entry_holo3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 8 40 40 0 0 8 40 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0544 ordered_query2720 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0576 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 40 8 40 197 3 1 1 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0576 ordered_query0576 mixed_map197 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 8 40 8 197 3 8 8 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query2688 ordered_query2688 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40
    40 8 8 0 0 40 8 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query2720 ordered_query0544 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2688 (by decide +kernel) )) scalar030_06)

theorem coefficient_0540_0597 :
    rowColumnCheck integerGrams directData pair0540 597 = true :=
  row_decoded_column integerGrams directData pair0540 pair0597 597 pair_query0597.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0540 pair0597 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0540 pair0597 8 40 9 39 0 0 0 0 0 pair_query0540.permutations pair_query0597.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0540 pair0597 540 597 197 3 1 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0540 pair_query0597 holo_map197 holo_dim3 holo_nums3 entry_holo3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 9
    39 40 8 1 2 27 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0545 ordered_query2653 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0107 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 39 9 40 205 3 1 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0575 ordered_query0643 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0021
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 9 39 8 205 3 10 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2689 ordered_query2621 mixed_map205 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 39 9 8 8 1 37 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2719 ordered_query0611 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1492 (by decide +kernel) )) scalar065_10)

theorem coefficient_0540_0653 :
    rowColumnCheck integerGrams directData pair0540 653 = true :=
  row_decoded_column integerGrams directData pair0540 pair0653 653 pair_query0653.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0540 pair0653 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0540 pair0653 8 40 10 38 0 0 0 0 0 pair_query0540.permutations pair_query0653.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0540 pair0653 540 653 197 3 1 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0540 pair_query0653 holo_map197 holo_dim3 holo_nums3 entry_holo3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 10
    38 40 136 1 2 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0546 ordered_query2586 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0107 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 38 10 40 77 3 1 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0574 ordered_query0710 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 10 38 8 77 3 10 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2690 ordered_query2554 mixed_map077 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 38 10 8 136 1 37 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2718 ordered_query0678
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1492 (by decide +kernel) )) scalar065_10)

theorem coefficient_0540_0708 :
    rowColumnCheck integerGrams directData pair0540 708 = true :=
  row_decoded_column integerGrams directData pair0540 pair0708 708 pair_query0708.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0540 pair0708 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0540
    pair0708 8 40 11 37 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0540.permutations pair_query0708.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0540 pair0708 540 708 197 3 1 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0540 pair_query0708 holo_map197
    holo_dim3 holo_nums3 entry_holo3_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 11 37 40 128 1 2 7 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0547 ordered_query2519 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 37 11 40 69 2 1 4 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0573 ordered_query0777 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0032 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 40 11 37 8 69 2 13 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2691 ordered_query2487 mixed_map069
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0374 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 37 11 8 128 1 17 12 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2717 ordered_query0745 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0692 (by decide +kernel) )) scalar030_03)

theorem coefficient_0540_0926 :
    rowColumnCheck integerGrams directData pair0540 926 = true :=
  row_decoded_column integerGrams directData pair0540 pair0926 926 pair_query0926.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0540 pair0926 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0540 pair0926 8 40 15 41 0 0 0 0 0 pair_query0540.permutations pair_query0926.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0540 pair0926 540 926 197 3 1 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0540 pair_query0926 holo_map197 holo_dim3 holo_nums3 entry_holo3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 15
    41 40 132 2 20 14 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0551 ordered_query2787 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0574 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 41 15 40 65 2 8 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0577 ordered_query1045 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 15 41 8 65 2 13 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2695 ordered_query2755 mixed_map065 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0383 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 41 15 8 132 2 5 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2721 ordered_query1013 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0165 (by decide +kernel) )) scalar065_10)

theorem coefficient_0540_2137 :
    rowColumnCheck integerGrams directData pair0540 2137 = true :=
  row_decoded_column integerGrams directData pair0540 pair2137 2137 pair_query2137.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0540 pair2137 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0540 pair2137 8 40 50 62 0 0 0 0 0 pair_query0540.permutations pair_query2137.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0540 pair2137 540 2137 197 3 1 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0540 pair_query2137 holo_map197 holo_dim3 holo_nums3 entry_holo3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 50
    62 40 213 3 1 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0586 ordered_query4194 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0035 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 62 50 40 16 1 5 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0598 ordered_query3390 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 50 62 8 16 1 33 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2730 ordered_query4162
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1335 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 62 50 8 213 3 14 8 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2742 ordered_query3358 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0260 (by decide +kernel) )) scalar065_10)

theorem coefficient_0540_2166 :
    rowColumnCheck integerGrams directData pair0540 2166 = true :=
  row_decoded_column integerGrams directData pair0540 pair2166 2166 pair_query2166.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0540 pair2166 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0540 pair2166 8 40 52 60 0 0 0 0 0 pair_query0540.permutations pair_query2166.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0540 pair2166 540 2166 197 3 1 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0540 pair_query2166 holo_map197 holo_dim3 holo_nums3 entry_holo3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 52
    60 40 17 1 5 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0588 ordered_query4060 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0233 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 60 52 40 212 3 1 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0596 ordered_query3524 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 52 60 8 212 3 16 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2732 ordered_query4028 mixed_map212 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 60 52 8 17 1 23 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2740 ordered_query3492
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0935 (by decide +kernel) )) scalar065_10)

theorem coefficient_0541_0043 :
    rowColumnCheck integerGrams directData pair0541 43 = true :=
  row_decoded_column integerGrams directData pair0541 pair0043 43 pair_query0043.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0541 pair0043 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0541 pair0043 8 41 0 43 0 0 0 0 0 pair_query0541.permutations pair_query0043.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0541 pair0043 541 43 65 2 8 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0541 pair_query0043 holo_map065 holo_dim2 holo_nums2 entry_holo2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 0
    43 41 68 1 10 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0536 ordered_query2922 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0437 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 43 0 41 5 2 8 0 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0579 ordered_query0041 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 0 43 8 5 2 17 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2747 ordered_query2889 mixed_map005 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0495 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 43 0 8 68 1 27 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2790 ordered_query0008 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1080 (by decide +kernel) )) scalar065_10)

theorem coefficient_0541_0300 :
    rowColumnCheck integerGrams directData pair0541 300 = true :=
  row_decoded_column integerGrams directData pair0541 pair0300 300 pair_query0300.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0541 pair0300 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0541 pair0300 8 41 4 42 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0541.permutations
    pair_query0300.permutations (row_hnum_of_cached_queries integerGrams directData pair0541 pair0300 541 300 65 2 8 9 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query0541 pair_query0300 holo_map065 holo_dim2 holo_nums2 entry_holo2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 4 42 41 64 1 20 27 40 (-1) (-1) (-12648297200492626168200029325)
    (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0540 ordered_query2855 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0827 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 42 4 41 1 1 5 4 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0578 ordered_query0309 First066Data.first066_mixed_map001
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0204 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 4 42 8 1 1 14 15 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query2751 ordered_query2822 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0575 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 41 42 4 8 64 1 37 30 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query2789 ordered_query0276 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1510 (by decide +kernel) )) scalar030_02)

theorem coefficient_0541_0541 :
    rowColumnCheck integerGrams directData pair0541 541 = true :=
  row_decoded_column integerGrams directData pair0541 pair0541 541 pair_query0541.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0541 pair0541 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0541 pair0541 8 41 8 41 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0541.permutations
    pair_query0541.permutations (row_hnum_of_cached_queries integerGrams directData pair0541 pair0541 541 541 65 2 8 8 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0541
    pair_query0541 holo_map065 holo_dim2 holo_nums2 entry_holo2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 8 41 41 0 0 8 41 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0544 ordered_query2788 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0577 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 41 8 41 65 2 8 8 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0577 ordered_query0577 mixed_map065 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 8 41 8 65 2 19 19 28 (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query2755 ordered_query2755 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0551 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41
    41 8 8 0 0 41 8 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query2788 ordered_query0544 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2755 (by decide +kernel) )) scalar047_03)

theorem coefficient_0541_0763 :
    rowColumnCheck integerGrams directData pair0541 763 = true :=
  row_decoded_column integerGrams directData pair0541 pair0763 763 pair_query0763.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0541 pair0763 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0541 pair0763 8 41 12 37 0 0 0 0 0 pair_query0541.permutations pair_query0763.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0541 pair0763 541 763 65 2 8 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0541 pair_query0763 holo_map065 holo_dim2 holo_nums2 entry_holo2_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 12
    37 41 4 1 20 7 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0548 ordered_query2520 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0807 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 37 12 41 69 2 1 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0573 ordered_query0845 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0037
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 12 37 8 69 2 18 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2759 ordered_query2487 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0514 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 37 12 8 4 1 17 30 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2784 ordered_query0812 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0710 (by decide +kernel) )) scalar065_10)

theorem coefficient_0541_0818 :
    rowColumnCheck integerGrams directData pair0541 818 = true :=
  row_decoded_column integerGrams directData pair0541 pair0818 818 pair_query0818.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0541 pair0818 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0541 pair0818 8 41 13 38 0 0 0 0 0 pair_query0541.permutations pair_query0818.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0541 pair0818 541 818 65 2 8 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0541 pair_query0818 holo_map065 holo_dim2 holo_nums2 entry_holo2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 13
    38 41 12 2 20 5 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0549 ordered_query2587 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0565 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 38 13 41 77 3 1 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0574 ordered_query0912 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0024
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 13 38 8 77 3 12 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2760 ordered_query2554 mixed_map077 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 38 13 8 12 2 14 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2785 ordered_query0879 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0417 (by decide +kernel) )) scalar065_10)

theorem coefficient_0541_0872 :
    rowColumnCheck integerGrams directData pair0541 872 = true :=
  row_decoded_column integerGrams directData pair0541 pair0872 872 pair_query0872.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0541 pair0872 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0541 pair0872 8 41 14 39 0 0 0 0 0 pair_query0541.permutations pair_query0872.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0541 pair0872 541 872 65 2 8 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0541 pair_query0872 holo_map065 holo_dim2 holo_nums2 entry_holo2_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 14
    39 41 140 2 20 5 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0550 ordered_query2654 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0565 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 39 14 41 205 3 1 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0575 ordered_query0979 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 14 39 8 205 3 12 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2761 ordered_query2621 mixed_map205 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 39 14 8 140 2 14 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2786 ordered_query0946 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0417 (by decide +kernel) )) scalar065_10)

theorem coefficient_0541_0925 :
    rowColumnCheck integerGrams directData pair0541 925 = true :=
  row_decoded_column integerGrams directData pair0541 pair0925 925 pair_query0925.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0541 pair0925 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0541 pair0925 8 41 15 40 0 0 0 0 0 pair_query0541.permutations pair_query0925.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0541 pair0925 541 925 65 2 8 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0541 pair_query0925 holo_map065 holo_dim2 holo_nums2 entry_holo2_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 15
    40 41 132 2 20 5 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0551 ordered_query2721 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0565 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 40 15 41 197 3 1 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0576 ordered_query1046 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 15 40 8 197 3 12 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2762 ordered_query2688 mixed_map197 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 40 15 8 132 2 14 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2787 ordered_query1013 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0417 (by decide +kernel) )) scalar065_10)

theorem coefficient_0541_1265 :
    rowColumnCheck integerGrams directData pair0541 1265 = true :=
  row_decoded_column integerGrams directData pair0541 pair1265 1265 pair_query1265.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0541 pair1265 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0541 pair1265 8 41 22 44 0 0 0 0 0 pair_query0541.permutations pair_query1265.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0541 pair1265 541 1265 65 2 8 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0541 pair_query1265 holo_map065 holo_dim2 holo_nums2 entry_holo2_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    22 44 41 6 2 8 14 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0558 ordered_query2989 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0238 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 44 22 41 71 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0580 ordered_query1515 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 22 44 8 71 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2769 ordered_query2956 mixed_map071 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 44 22 8 6 2 5 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2791 ordered_query1482 mixed_map006
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0159 (by decide +kernel) )) scalar065_10)

theorem coefficient_0541_1553 :
    rowColumnCheck integerGrams directData pair0541 1553 = true :=
  row_decoded_column integerGrams directData pair0541 pair1553 1553 pair_query1553.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0541 pair1553 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0541 pair1553 8 41 29 45 0 0 0 0 0 pair_query0541.permutations pair_query1553.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0541 pair1553 541 1553 65 2 8 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0541 pair_query1553 holo_map065 holo_dim2 holo_nums2 entry_holo2_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    29 45 41 38 2 8 14 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0565 ordered_query3056 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0238 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 45 29 41 103 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0581 ordered_query1984 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 29 45 8 103 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2776 ordered_query3023 mixed_map103 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 45 29 8 38 2 5 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2792 ordered_query1951 mixed_map038
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0159 (by decide +kernel) )) scalar065_10)

theorem coefficient_0541_1792 :
    rowColumnCheck integerGrams directData pair0541 1792 = true :=
  row_decoded_column integerGrams directData pair0541 pair1792 1792 pair_query1792.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0541 pair1792 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0541 pair1792 8 41 36 46 0 0 0 0 0 pair_query0541.permutations pair_query1792.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0541 pair1792 541 1792 65 2 8 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0541 pair_query1792 holo_map065 holo_dim2 holo_nums2 entry_holo2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    36 46 41 36 2 8 14 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0572 ordered_query3123 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0238 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 46 36 41 101 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0582 ordered_query2453 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 36 46 8 101 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2783 ordered_query3090
    First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 46 36 8 36 2 5 19 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2793 ordered_query2420 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0159 (by decide +kernel) )) scalar065_10)

theorem coefficient_0541_2084 :
    rowColumnCheck integerGrams directData pair0541 2084 = true :=
  row_decoded_column integerGrams directData pair0541 pair2084 2084 pair_query2084.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0541 pair2084 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0541 pair2084 8 41 47 63 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query0541.permutations
    pair_query2084.permutations (row_hnum_of_cached_queries integerGrams directData pair0541 pair2084 541 2084 65 2 8 10 14 (-1) 1 (-181455657647865285794310501300) 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0541
    pair_query2084 holo_map065 holo_dim2 holo_nums2 entry_holo2_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 47 63 41 85 2 1 27 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query0583 ordered_query4262 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    63 47 41 20 2 8 20 28 1 (-1) 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0599 ordered_query3190 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 47 63 8 20 2 25 19 28 (-1) 1 34242231940427512342629963675 (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query2794 ordered_query4229 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0719 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 41 63 47 8 85 2 22 10 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query2810 ordered_query3157 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0626 (by decide +kernel) )) scalar047_00)

theorem coefficient_0541_2153 :
    rowColumnCheck integerGrams directData pair0541 2153 = true :=
  row_decoded_column integerGrams directData pair0541 pair2153 2153 pair_query2153.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0541 pair2153 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0541 pair2153 8 41 51 62 0 0 0 0 0 pair_query0541.permutations pair_query2153.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0541 pair2153 541 2153 65 2 8 13 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0541 pair_query2153 holo_map065 holo_dim2 holo_nums2 entry_holo2_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    8 51 62 41 81 2 8 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0587 ordered_query4195 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0250 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 62 51 41 16 1 5 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0598 ordered_query3458 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 51 62 8 16 1 34 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2798 ordered_query4162
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1375 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 62 51 8 81 2 23 19 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2809 ordered_query3425 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0663 (by decide +kernel) )) scalar065_10)

theorem coefficient_0541_2167 :
    rowColumnCheck integerGrams directData pair0541 2167 = true :=
  row_decoded_column integerGrams directData pair0541 pair2167 2167 pair_query2167.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0541 pair2167 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0541 pair2167 8 41 52 61 0 0 0 0 0 pair_query0541.permutations pair_query2167.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0541 pair2167 541 2167 65 2 8 12 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0541 pair_query2167 holo_map065 holo_dim2 holo_nums2 entry_holo2_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    8 52 61 41 17 1 5 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0588 ordered_query4128 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0234 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 8 61 52 41 80 2 8 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0597 ordered_query3525 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0246 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 52 61 8 80 2 27 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2799 ordered_query4095
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0775 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 61 52 8 17 1 24 15 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query2808 ordered_query3492 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0975 (by decide +kernel) )) scalar065_10)

theorem coefficient_0541_2177 :
    rowColumnCheck integerGrams directData pair0541 2177 = true :=
  row_decoded_column integerGrams directData pair0541 pair2177 2177 pair_query2177.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0541 pair2177 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0541
    pair2177 8 41 53 57 (-181455657647865285794310501300) 34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675 pair_query0541.permutations pair_query2177.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0541 pair2177 541 2177 65 2 8 11 14 (-1) 1 181455657647865285794310501300 (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0541 pair_query2177 holo_map065
    holo_dim2 holo_nums2 entry_holo2_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 53 57 41 21 2 8 24 28 1 (-1) (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
    ordered_query0589 ordered_query3860 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 57 53 41 84 2 1 23 28 1 1
    8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0593 ordered_query3592 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 53 57 8 84 2 26 10 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query2800
    ordered_query3827 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0738 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 57 53 8 21 2 21 19 28
    (-1) 1 (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query2804 ordered_query3559 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0607
    (by decide +kernel) )) scalar030_01)

theorem coefficient_0542_0037 :
    rowColumnCheck integerGrams directData pair0542 37 = true :=
  row_decoded_column integerGrams directData pair0542 pair0037 37 pair_query0037.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0542 pair0037 23865452385123749400000000000 0 4 ((-4375064988034342296894599400) +
    ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0542 pair0037 8 42 0 37 (-4375064988034342296894599400) (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670) pair_query0542.permutations
    pair_query0037.permutations (row_hnum_of_cached_queries integerGrams directData pair0542 pair0037 542 37 1 1 5 0 20 1 1 (-4375064988034342296894599400) (-4375064988034342296894599400) _ _ IntegerQuarticData.holo1 pair_query0542
    pair_query0037 holo_map001 holo_dim1 holo_nums1 entry_holo1_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 0 37 42 68 1 10 7 40 1 1 (-35964312992178502628690843850) (-35964312992178502628690843850)
    IntegerQuarticData.mixed1 ordered_query0536 ordered_query2521 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0407 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    37 0 42 69 2 1 0 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query0573 ordered_query0042 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 0 37 8 69 2 17 10 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query2814
    ordered_query2487 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0486 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 37 0 8 68 1 17 0 40 1 1
    (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1 ordered_query2851 ordered_query0008 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0680
    (by decide +kernel) )) scalar057_05)

theorem coefficient_0542_0104 :
    rowColumnCheck integerGrams directData pair0542 104 = true :=
  row_decoded_column integerGrams directData pair0542 pair0104 104 pair_query0104.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0542 pair0104 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0542
    pair0104 8 42 1 38 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0542.permutations pair_query0104.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0542 pair0104 542 104 1 1 5 1 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0542 pair_query0104 holo_map001
    holo_dim1 holo_nums1 entry_holo1_0101 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 1 38 42 76 2 10 5 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0537 ordered_query2588 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 38 1 42 77 3 1 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0574 ordered_query0109 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0018 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 42 1 38 8 77 3 11 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2815 ordered_query2554 mixed_map077
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 38 1 8 76 2 14 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2852 ordered_query0075 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0393 (by decide +kernel) )) scalar057_04)

theorem coefficient_0542_0170 :
    rowColumnCheck integerGrams directData pair0542 170 = true :=
  row_decoded_column integerGrams directData pair0542 pair0170 170 pair_query0170.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0542 pair0170 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0542
    pair0170 8 42 2 39 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0542.permutations pair_query0170.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0542 pair0170 542 170 1 1 5 2 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0542 pair_query0170 holo_map001
    holo_dim1 holo_nums1 entry_holo1_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 2 39 42 204 2 10 5 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0538 ordered_query2655 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 39 2 42 205 3 1 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0575 ordered_query0176 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0018 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 42 2 39 8 205 3 11 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2816 ordered_query2621 mixed_map205
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 39 2 8 204 2 14 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2853 ordered_query0142 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0393 (by decide +kernel) )) scalar057_04)

theorem coefficient_0542_0235 :
    rowColumnCheck integerGrams directData pair0542 235 = true :=
  row_decoded_column integerGrams directData pair0542 pair0235 235 pair_query0235.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0542 pair0235 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0542
    pair0235 8 42 3 40 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0542.permutations pair_query0235.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0542 pair0235 542 235 1 1 5 3 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0542 pair_query0235 holo_map001
    holo_dim1 holo_nums1 entry_holo1_0103 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 3 40 42 196 2 10 5 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0539 ordered_query2722 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 40 3 42 197 3 1 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0576 ordered_query0243 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0018 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 42 3 40 8 197 3 11 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2817 ordered_query2688 mixed_map197
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 40 3 8 196 2 14 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2854 ordered_query0209 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0393 (by decide +kernel) )) scalar057_04)

theorem coefficient_0542_0299 :
    rowColumnCheck integerGrams directData pair0542 299 = true :=
  row_decoded_column integerGrams directData pair0542 pair0299 299 pair_query0299.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0542 pair0299 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0542 pair0299 8 42 4 41 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0542.permutations
    pair_query0299.permutations (row_hnum_of_cached_queries integerGrams directData pair0542 pair0299 542 299 1 1 5 4 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0542
    pair_query0299 holo_map001 holo_dim1 holo_nums1 entry_holo1_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 4 41 42 64 1 20 37 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0540 ordered_query2789 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0837 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 41 4 42 65 2 8 9 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0577 ordered_query0310 mixed_map065
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 4 41 8 65 2 18 19 28 (-1) (-1) (-42773871995809451815868459910)
    (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query2818 ordered_query2755 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0523 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 42 41 4 8 64 1 27 30 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query2855 ordered_query0276 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1110 (by decide +kernel) )) scalar057_01)

theorem coefficient_0542_0542 :
    rowColumnCheck integerGrams directData pair0542 542 = true :=
  row_decoded_column integerGrams directData pair0542 pair0542 542 pair_query0542.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0542 pair0542 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0542 pair0542 8 42 8 42 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query0542.permutations
    pair_query0542.permutations (row_hnum_of_cached_queries integerGrams directData pair0542 pair0542 542 542 1 1 5 5 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query0542
    pair_query0542 holo_map001 holo_dim1 holo_nums1 entry_holo1_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 8 42 42 0 0 8 42 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query0544 ordered_query2856 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0578 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 42 8 42 1 1 5 5 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query0578 ordered_query0578 First066Data.first066_mixed_map001
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 8 42 8 1 1 15 15 40 1 1 61196694236783576917137692000
    61196694236783576917137692000 IntegerQuarticData.mixed1 ordered_query2822 ordered_query2822 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0615 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 42 42 8 8 0 0 42 8 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query2856 ordered_query0544
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2822 (by decide +kernel) )) scalar057_06)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
