/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First003/Proofs/ColumnBatches/Batch011
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First003/Proofs/ColumnBatches/Batch011.coefficient_0254_1909
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Entries003Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Entries011Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0254_1909 :
    rowColumnCheck integerGrams directData pair0254 1909 = true :=
  row_decoded_column integerGrams directData pair0254 pair1909 1909 pair_query1909.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0254 pair1909 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0254 pair1909 3 59 40 49 0 0 0 0 0 pair_query0254.permutations pair_query1909.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0254 pair1909 254 1909 24 2 9 12 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0254 pair_query1909 holo_map024 holo_dim2 holo_nums2 entry_holo2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    40 49 59 1 1 3 22 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0241 ordered_query3342 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0142 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 49 40 59 25 2 9 23 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0250 ordered_query2739 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0275 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 40 49 3 25 2 26 18 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3993 ordered_query3286 mixed_map025 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0746 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 49 40 3 1 1 32 13 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4002 ordered_query2683
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1293 (by decide +kernel) )) scalar065_10)

theorem coefficient_0255_0057 :
    rowColumnCheck integerGrams directData pair0255 57 = true :=
  row_decoded_column integerGrams directData pair0255 pair0057 57 pair_query0057.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0255 pair0057 23865452385123749400000000000 0 4 ((-4375064988034342296894599400) +
    ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0255 pair0057 3 60 0 57 (-4375064988034342296894599400) (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670) pair_query0255.permutations
    pair_query0057.permutations (row_hnum_of_cached_queries integerGrams directData pair0255 pair0057 255 57 16 1 3 0 20 1 1 (-4375064988034342296894599400) (-4375064988034342296894599400) _ _ IntegerQuarticData.holo1 pair_query0255
    pair_query0057 holo_map016 holo_dim1 holo_nums1 entry_holo1_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 0 57 60 128 1 10 9 40 1 1 (-35964312992178502628690843850) (-35964312992178502628690843850)
    IntegerQuarticData.mixed1 ordered_query0201 ordered_query3879 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0409 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    57 0 60 144 2 1 0 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query0258 ordered_query0060 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 0 57 3 144 2 17 10 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540)
    IntegerQuarticData.mixed2 ordered_query4020 ordered_query3822 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0486 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 60 57 0 3 128 1 19 0 40 1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1 ordered_query4077 ordered_query0003 mixed_map128 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0760 (by decide +kernel) )) scalar057_05)

theorem coefficient_0255_0124 :
    rowColumnCheck integerGrams directData pair0255 124 = true :=
  row_decoded_column integerGrams directData pair0255 pair0124 124 pair_query0124.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0255 pair0124 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0255 pair0124 3 60 1 58 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0255.permutations
    pair_query0124.permutations (row_hnum_of_cached_queries integerGrams directData pair0255 pair0124 255 124 16 1 3 1 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0255
    pair_query0124 holo_map016 holo_dim1 holo_nums1 entry_holo1_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 1 58 60 136 1 30 29 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0202 ordered_query3946 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1229 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 58 1 60 152 2 9 8 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0259 ordered_query0127
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0260 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 1 58 3 152 2 19 18 28 (-1) (-1)
    (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query4021 ordered_query3889 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0550 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 58 1 3 136 1 39 20 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query4078
    ordered_query0070 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1580 (by decide +kernel) )) scalar057_01)

theorem coefficient_0255_0190 :
    rowColumnCheck integerGrams directData pair0255 190 = true :=
  row_decoded_column integerGrams directData pair0255 pair0190 190 pair_query0190.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0255 pair0190 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0255 pair0190 3 60 2 59 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0255.permutations
    pair_query0190.permutations (row_hnum_of_cached_queries integerGrams directData pair0255 pair0190 255 190 16 1 3 2 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0255
    pair_query0190 holo_map016 holo_dim1 holo_nums1 entry_holo1_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 2 59 60 8 1 30 29 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130)
    IntegerQuarticData.mixed1 ordered_query0203 ordered_query4013 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1229 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    59 2 60 24 2 9 8 28 1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0260 ordered_query0194 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0260 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 2 59 3 24 2 19 18 28 1 1 (-42773871995809451815868459910) (-42773871995809451815868459910)
    IntegerQuarticData.mixed2 ordered_query4022 ordered_query3956 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0550 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 60 59 2 3 8 1 39 20 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query4079 ordered_query0137 mixed_map008 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1580 (by decide +kernel) )) scalar057_01)

theorem coefficient_0255_0255 :
    rowColumnCheck integerGrams directData pair0255 255 = true :=
  row_decoded_column integerGrams directData pair0255 pair0255 255 pair_query0255.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0255 pair0255 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0255 pair0255 3 60 3 60 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query0255.permutations
    pair_query0255.permutations (row_hnum_of_cached_queries integerGrams directData pair0255 pair0255 255 255 16 1 3 3 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query0255
    pair_query0255 holo_map016 holo_dim1 holo_nums1 entry_holo1_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 60 60 0 0 3 60 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query0204 ordered_query4080 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0261 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 60 3 60 16 1 3 3 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query0261 ordered_query0261 First066Data.first066_mixed_map016
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 3 60 3 16 1 13 13 40 1 1 61196694236783576917137692000
    61196694236783576917137692000 IntegerQuarticData.mixed1 ordered_query4023 ordered_query4023 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0533 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 60 60 3 3 0 0 60 3 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query4080 ordered_query0204
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4023 (by decide +kernel) )) scalar057_06)

theorem coefficient_0255_0319 :
    rowColumnCheck integerGrams directData pair0255 319 = true :=
  row_decoded_column integerGrams directData pair0255 pair0319 319 pair_query0319.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0255 pair0319 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0255
    pair0319 3 60 4 61 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0255.permutations pair_query0319.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0255 pair0319 255 319 16 1 3 4 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0255 pair_query0319 holo_map016
    holo_dim1 holo_nums1 entry_holo1_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 4 61 60 132 2 1 16 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0205 ordered_query4147 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 61 4 60 148 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0262 ordered_query0328 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 60 4 61 3 148 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query4024 ordered_query4090 mixed_map148
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 61 4 3 132 2 7 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query4081 ordered_query0271 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0206 (by decide +kernel) )) scalar057_04)

theorem coefficient_0255_0562 :
    rowColumnCheck integerGrams directData pair0255 562 = true :=
  row_decoded_column integerGrams directData pair0255 pair0562 562 pair_query0562.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0255 pair0562 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0255
    pair0562 3 60 8 62 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0255.permutations pair_query0562.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0255 pair0562 255 562 16 1 3 5 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0255 pair_query0562 holo_map016
    holo_dim1 holo_nums1 entry_holo1_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 8 62 60 196 2 1 16 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0209 ordered_query4214 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 62 8 60 212 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0263 ordered_query0596 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 60 8 62 3 212 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query4028 ordered_query4157 mixed_map212
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 62 8 3 196 2 7 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query4082 ordered_query0539 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0206 (by decide +kernel) )) scalar057_04)

theorem coefficient_0255_0789 :
    rowColumnCheck integerGrams directData pair0255 789 = true :=
  row_decoded_column integerGrams directData pair0255 pair0789 789 pair_query0789.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0255 pair0789 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0255
    pair0789 3 60 12 63 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0255.permutations pair_query0789.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0255 pair0789 255 789 16 1 3 6 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0255 pair_query0789 holo_map016
    holo_dim1 holo_nums1 entry_holo1_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 12 63 60 192 2 1 16 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0213 ordered_query4281 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 63 12 60 208 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0264 ordered_query0864 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 60 12 63 3 208 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query4032 ordered_query4224 mixed_map208
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 63 12 3 192 2 7 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query4083 ordered_query0807 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0206 (by decide +kernel) )) scalar057_04)

theorem coefficient_0255_1000 :
    rowColumnCheck integerGrams directData pair0255 1000 = true :=
  row_decoded_column integerGrams directData pair0255 pair1000 1000 pair_query1000.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0255 pair1000 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0255
    pair1000 3 60 16 64 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0255.permutations pair_query1000.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0255 pair1000 255 1000 16 1 3 7 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0255 pair_query1000 holo_map016
    holo_dim1 holo_nums1 entry_holo1_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 16 64 60 130 2 1 16 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0217 ordered_query4348 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 64 16 60 146 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0265 ordered_query1132 First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 16 64 3 146 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query4036
    ordered_query4291 First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 64 16 3 130 2 7 10 28
    1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query4084 ordered_query1075 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0206
    (by decide +kernel) )) scalar057_04)

theorem coefficient_0255_1330 :
    rowColumnCheck integerGrams directData pair0255 1330 = true :=
  row_decoded_column integerGrams directData pair0255 pair1330 1330 pair_query1330.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0255 pair1330 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0255
    pair1330 3 60 23 65 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0255.permutations pair_query1330.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0255 pair1330 255 1330 16 1 3 8 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0255 pair_query1330 holo_map016
    holo_dim1 holo_nums1 entry_holo1_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 23 65 60 162 2 1 16 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0224 ordered_query4415 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 65 23 60 178 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0266 ordered_query1601 First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 23 65 3 178 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query4043
    ordered_query4358 First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 65 23 3 162 2 7 10 28
    1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query4085 ordered_query1544 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0206
    (by decide +kernel) )) scalar057_04)

theorem coefficient_0255_1611 :
    rowColumnCheck integerGrams directData pair0255 1611 = true :=
  row_decoded_column integerGrams directData pair0255 pair1611 1611 pair_query1611.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0255 pair1611 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0255
    pair1611 3 60 30 66 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0255.permutations pair_query1611.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0255 pair1611 255 1611 16 1 3 9 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0255 pair_query1611 holo_map016
    holo_dim1 holo_nums1 entry_holo1_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 30 66 60 160 2 1 16 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0231 ordered_query4482 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 66
    30 60 176 3 0 1 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0267 ordered_query2070 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 30 66 3 176 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query4050 ordered_query4425 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 66
    30 3 160 2 7 10 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query4086 ordered_query2013 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0206 (by decide +kernel) )) scalar057_04)

theorem coefficient_0255_1823 :
    rowColumnCheck integerGrams directData pair0255 1823 = true :=
  row_decoded_column integerGrams directData pair0255 pair1823 1823 pair_query1823.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0255 pair1823 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0255 pair1823 3 60 37 47 0 0 0 0 0 pair_query0255.permutations pair_query1823.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0255 pair1823 255 1823 16 1 3 10 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0255 pair_query1823 holo_map016 holo_dim1 holo_nums1 entry_holo1_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    37 47 60 129 2 1 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0238 ordered_query3209 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 47 37 60 145 2 1 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0248 ordered_query2539 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 37 47 3 145 2 25 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4057 ordered_query3152 mixed_map145 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0710 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 47 37 3 129 2 25 10 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4067 ordered_query2482 mixed_map129
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0710 (by decide +kernel) )) scalar065_10)

theorem coefficient_0255_1853 :
    rowColumnCheck integerGrams directData pair0255 1853 = true :=
  row_decoded_column integerGrams directData pair0255 pair1853 1853 pair_query1853.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0255 pair1853 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0255 pair1853 3 60 38 48 0 0 0 0 0 pair_query0255.permutations pair_query1853.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0255 pair1853 255 1853 16 1 3 11 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0255 pair_query1853 holo_map016 holo_dim1 holo_nums1 entry_holo1_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    38 48 60 137 2 9 22 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0239 ordered_query3276 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0274 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 48 38 60 153 2 9 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0249 ordered_query2606 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0274 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 38 48 3 153 2 27 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4058 ordered_query3219 mixed_map153 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0774 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 48 38 3 137 2 27 18 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4068 ordered_query2549
    mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0774 (by decide +kernel) )) scalar065_10)

theorem coefficient_0255_1882 :
    rowColumnCheck integerGrams directData pair0255 1882 = true :=
  row_decoded_column integerGrams directData pair0255 pair1882 1882 pair_query1882.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0255 pair1882 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0255 pair1882 3 60 39 49 0 0 0 0 0 pair_query0255.permutations pair_query1882.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0255 pair1882 255 1882 16 1 3 12 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0255 pair_query1882 holo_map016 holo_dim1 holo_nums1 entry_holo1_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    39 49 60 9 2 9 22 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0240 ordered_query3343 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0274 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 49 39 60 25 2 9 22 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0250 ordered_query2673 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0274 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 39 49 3 25 2 27 18 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4059 ordered_query3286 mixed_map025 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0774 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 49 39 3 9 2 27 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4069 ordered_query2616 mixed_map009
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0774 (by decide +kernel) )) scalar065_10)

theorem coefficient_0255_1910 :
    rowColumnCheck integerGrams directData pair0255 1910 = true :=
  row_decoded_column integerGrams directData pair0255 pair1910 1910 pair_query1910.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0255 pair1910 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0255 pair1910 3 60 40 50 0 0 0 0 0 pair_query0255.permutations pair_query1910.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0255 pair1910 255 1910 16 1 3 13 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0255 pair_query1910 holo_map016 holo_dim1 holo_nums1 entry_holo1_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    40 50 60 1 1 3 23 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0241 ordered_query3410 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0143 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 50 40 60 17 1 3 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0251 ordered_query2740 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0143 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 40 50 3 17 1 33 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4060 ordered_query3353
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1333 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 50 40 3 1 1 33 13 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4070 ordered_query2683 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1333 (by decide +kernel) )) scalar065_10)

theorem coefficient_0255_1937 :
    rowColumnCheck integerGrams directData pair0255 1937 = true :=
  row_decoded_column integerGrams directData pair0255 pair1937 1937 pair_query1937.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0255 pair1937 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0255 pair1937 3 60 41 51 0 0 0 0 0 pair_query0255.permutations pair_query1937.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0255 pair1937 255 1937 16 1 3 14 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0255 pair_query1937 holo_map016 holo_dim1 holo_nums1 entry_holo1_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    41 51 60 133 3 0 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0242 ordered_query3477 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0015 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 51 41 60 149 3 0 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0252 ordered_query2807 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 41 51 3 149 3 16 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4061 ordered_query3420 mixed_map149 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 51 41 3 133 3 16 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4071 ordered_query2750 mixed_map133
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) )) scalar065_10)

theorem coefficient_0255_1963 :
    rowColumnCheck integerGrams directData pair0255 1963 = true :=
  row_decoded_column integerGrams directData pair0255 pair1963 1963 pair_query1963.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0255 pair1963 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0255 pair1963 3 60 42 52 0 0 0 0 0 pair_query0255.permutations pair_query1963.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0255 pair1963 255 1963 16 1 3 15 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0255 pair_query1963 holo_map016 holo_dim1 holo_nums1 entry_holo1_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    42 52 60 197 3 0 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0243 ordered_query3544 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0015 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 52 42 60 213 3 0 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0253 ordered_query2874 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 42 52 3 213 3 16 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4062 ordered_query3487 mixed_map213 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 52 42 3 197 3 16 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4072 ordered_query2817 mixed_map197
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) )) scalar065_10)

theorem coefficient_0255_1988 :
    rowColumnCheck integerGrams directData pair0255 1988 = true :=
  row_decoded_column integerGrams directData pair0255 pair1988 1988 pair_query1988.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0255 pair1988 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0255 pair1988 3 60 43 53 0 0 0 0 0 pair_query0255.permutations pair_query1988.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0255 pair1988 255 1988 16 1 3 16 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0255 pair_query1988 holo_map016 holo_dim1 holo_nums1 entry_holo1_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    43 53 60 193 3 0 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0244 ordered_query3611 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0015 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 53 43 60 209 3 0 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0254 ordered_query2941 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 43 53 3 209 3 16 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4063 ordered_query3554 mixed_map209 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 53 43 3 193 3 16 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4073 ordered_query2884 mixed_map193
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) )) scalar065_10)

theorem coefficient_0255_2012 :
    rowColumnCheck integerGrams directData pair0255 2012 = true :=
  row_decoded_column integerGrams directData pair0255 pair2012 2012 pair_query2012.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0255 pair2012 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0255 pair2012 3 60 44 54 0 0 0 0 0 pair_query0255.permutations pair_query2012.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0255 pair2012 255 2012 16 1 3 17 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0255 pair_query2012 holo_map016 holo_dim1 holo_nums1 entry_holo1_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    44 54 60 131 3 0 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0245 ordered_query3678 mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0015 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 54 44 60 147 3 0 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0255 ordered_query3008 mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 44 54 3 147 3 16 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4064 ordered_query3621 mixed_map147 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 54 44 3 131 3 16 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4074 ordered_query2951 mixed_map131
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) )) scalar065_10)

theorem coefficient_0255_2035 :
    rowColumnCheck integerGrams directData pair0255 2035 = true :=
  row_decoded_column integerGrams directData pair0255 pair2035 2035 pair_query2035.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0255 pair2035 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0255 pair2035 3 60 45 55 0 0 0 0 0 pair_query0255.permutations pair_query2035.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0255 pair2035 255 2035 16 1 3 18 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0255 pair_query2035 holo_map016 holo_dim1 holo_nums1 entry_holo1_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    45 55 60 163 3 0 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0246 ordered_query3745 mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0015 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 55 45 60 179 3 0 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0256 ordered_query3075 mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 45 55 3 179 3 16 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4065 ordered_query3688 mixed_map179 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 55 45 3 163 3 16 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4075 ordered_query3018 mixed_map163
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) )) scalar065_10)

theorem coefficient_0255_2057 :
    rowColumnCheck integerGrams directData pair0255 2057 = true :=
  row_decoded_column integerGrams directData pair0255 pair2057 2057 pair_query2057.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0255 pair2057 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0255 pair2057 3 60 46 56 0 0 0 0 0 pair_query0255.permutations pair_query2057.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0255 pair2057 255 2057 16 1 3 19 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0255 pair_query2057 holo_map016 holo_dim1 holo_nums1 entry_holo1_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    46 56 60 161 3 0 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0247 ordered_query3812 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0015 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 56 46 60 177 3 0 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0257 ordered_query3142 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 46 56 3 177 3 16 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4066 ordered_query3755
    First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 56 46 3 161 3 16 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4076 ordered_query3085 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) )) scalar065_10)

theorem coefficient_0256_0256 :
    rowColumnCheck integerGrams directData pair0256 256 = true :=
  row_decoded_column integerGrams directData pair0256 pair0256 256 pair_query0256.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0256 pair0256 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0256 pair0256 3 61 3 61 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0256.permutations
    pair_query0256.permutations (row_hnum_of_cached_queries integerGrams directData pair0256 pair0256 256 256 148 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0256
    pair_query0256 holo_map148 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 61 61 0 0 3 61 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0204 ordered_query4148 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0262 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 61 3 61 148 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0262 ordered_query0262 mixed_map148 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 3 61 3 148 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query4090 ordered_query4090 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61
    61 3 3 0 0 61 3 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query4148 ordered_query0204 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_4090 (by decide +kernel) )) scalar030_06)

theorem coefficient_0256_0318 :
    rowColumnCheck integerGrams directData pair0256 318 = true :=
  row_decoded_column integerGrams directData pair0256 pair0318 318 pair_query0318.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0256 pair0318 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0256
    pair0318 3 61 4 60 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0256.permutations pair_query0318.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0256 pair0318 256 318 148 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0256 pair_query0318 holo_map148
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 4 60 61 132 2 1 7 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0205 ordered_query4081 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 60 4 61 16 1 3 4 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0261 ordered_query0329 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 4 60 3 16 1 14 13 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query4091
    ordered_query4023 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0573 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 60 4 3 132 2 16 10 28
    1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query4147 ordered_query0271 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0458
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0256_0379 :
    rowColumnCheck integerGrams directData pair0256 379 = true :=
  row_decoded_column integerGrams directData pair0256 pair0379 379 pair_query0379.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0256 pair0379 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0256 pair0379 3 61 5 59 0 0 0 0 0 pair_query0256.permutations pair_query0379.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0256 pair0379 256 379 148 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0256 pair_query0379 holo_map148 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 5
    59 61 140 2 9 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0206 ordered_query4014 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0259 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 59 5 61 24 2 9 2 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0260 ordered_query0396 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0254 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 5 59 3 24 2 11 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4092 ordered_query3956
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0326 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 59 5 3 140 2 16 18 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4146 ordered_query0338 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0466 (by decide +kernel) )) scalar065_10)

theorem coefficient_0256_0439 :
    rowColumnCheck integerGrams directData pair0256 439 = true :=
  row_decoded_column integerGrams directData pair0256 pair0439 439 pair_query0439.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0256 pair0439 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0256 pair0439 3 61 6 58 0 0 0 0 0 pair_query0256.permutations pair_query0439.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0256 pair0439 256 439 148 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0256 pair_query0439 holo_map148 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 6
    58 61 12 2 9 7 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0207 ordered_query3947 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0259 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 58 6 61 152 2 9 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0259 ordered_query0463 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0254 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 6 58 3 152 2 11 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4093 ordered_query3889 First066Data.first066_mixed_map152
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0326 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 58 6 3 12 2 16 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4145
    ordered_query0405 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0466 (by decide +kernel) )) scalar065_10)

theorem coefficient_0256_0498 :
    rowColumnCheck integerGrams directData pair0256 498 = true :=
  row_decoded_column integerGrams directData pair0256 pair0498 498 pair_query0498.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0256 pair0498 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0256
    pair0498 3 61 7 57 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0256.permutations pair_query0498.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0256 pair0498 256 498 148 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0256 pair_query0498 holo_map148
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 7 57 61 4 1 3 9 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0208
    ordered_query3880 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 57 7 61 144 2 1 2 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0258 ordered_query0530 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 7 57 3 144 2 11 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query4094
    ordered_query3822 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 57 7 3 4 1 19 13 40 1
    1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query4144 ordered_query0472 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0773
    (by decide +kernel) )) scalar030_03)

theorem coefficient_0256_0734 :
    rowColumnCheck integerGrams directData pair0256 734 = true :=
  row_decoded_column integerGrams directData pair0256 pair0734 734 pair_query0734.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0256 pair0734 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0256 pair0734 3 61 11 63 0 0 0 0 0 pair_query0256.permutations pair_query0734.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0256 pair0734 256 734 148 3 0 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0256 pair_query0734 holo_map148 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 11 63
    61 68 1 3 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0212 ordered_query4282 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0159 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 63 11 61 208 3 0 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0264 ordered_query0798 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0005
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 11 63 3 208 3 13 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4098 ordered_query4224 mixed_map208 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 63 11 3 68 1 29 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4150 ordered_query0740 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1173 (by decide +kernel) )) scalar065_10)

theorem coefficient_0256_0947 :
    rowColumnCheck integerGrams directData pair0256 947 = true :=
  row_decoded_column integerGrams directData pair0256 pair0947 947 pair_query0947.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0256 pair0947 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0256 pair0947 3 61 15 62 0 0 0 0 0 pair_query0256.permutations pair_query0947.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0256 pair0947 256 947 148 3 0 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0256 pair_query0947 holo_map148 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 15 62
    61 64 1 3 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0216 ordered_query4215 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0149 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 62 15 61 212 3 0 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0263 ordered_query1066 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0006
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 15 62 3 212 3 12 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4102 ordered_query4157 mixed_map212 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 62 15 3 64 1 39 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4149 ordered_query1008 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1573 (by decide +kernel) )) scalar065_10)

theorem coefficient_0256_1911 :
    rowColumnCheck integerGrams directData pair0256 1911 = true :=
  row_decoded_column integerGrams directData pair0256 pair1911 1911 pair_query1911.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0256 pair1911 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0256 pair1911 3 61 40 51 0 0 0 0 0 pair_query0256.permutations pair_query1911.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0256 pair1911 256 1911 148 3 0 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0256 pair_query1911 holo_map148 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    40 51 61 1 1 3 24 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0241 ordered_query3478 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0144 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 51 40 61 149 3 0 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0252 ordered_query2741 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 40 51 3 149 3 17 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4127 ordered_query3420 mixed_map149 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 51 40 3 1 1 34 13 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4138 ordered_query2683
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1373 (by decide +kernel) )) scalar065_10)

theorem coefficient_0256_1936 :
    rowColumnCheck integerGrams directData pair0256 1936 = true :=
  row_decoded_column integerGrams directData pair0256 pair1936 1936 pair_query1936.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0256 pair1936 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0256 pair1936 3 61 41 50 0 0 0 0 0 pair_query0256.permutations pair_query1936.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0256 pair1936 256 1936 148 3 0 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0256 pair_query1936 holo_map148 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    41 50 61 133 3 0 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0242 ordered_query3411 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0014 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 50 41 61 17 1 3 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0251 ordered_query2808 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 41 50 3 17 1 34 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4128 ordered_query3353
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1373 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 50 41 3 133 3 17 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4137 ordered_query2750 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) )) scalar065_10)

theorem coefficient_0257_0257 :
    rowColumnCheck integerGrams directData pair0257 257 = true :=
  row_decoded_column integerGrams directData pair0257 pair0257 257 pair_query0257.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0257 pair0257 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0257 pair0257 3 62 3 62 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0257.permutations
    pair_query0257.permutations (row_hnum_of_cached_queries integerGrams directData pair0257 pair0257 257 257 212 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0257
    pair_query0257 holo_map212 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 62 62 0 0 3 62 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0204 ordered_query4216 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0263 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 62 3 62 212 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0263 ordered_query0263 mixed_map212 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 3 62 3 212 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query4157 ordered_query4157 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62
    62 3 3 0 0 62 3 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query4216 ordered_query0204 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_4157 (by decide +kernel) )) scalar030_06)

theorem coefficient_0257_0504 :
    rowColumnCheck integerGrams directData pair0257 504 = true :=
  row_decoded_column integerGrams directData pair0257 pair0504 504 pair_query0504.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0257 pair0504 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0257 pair0504 3 62 7 63 0 0 0 0 0 pair_query0257.permutations pair_query0504.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0257 pair0504 257 504 212 3 0 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0257 pair_query0504 holo_map212 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 7
    63 62 4 1 3 39 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0208 ordered_query4283 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0159 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 63 7 62 208 3 0 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0264 ordered_query0531 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0006
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 7 63 3 208 3 12 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4161 ordered_query4224 mixed_map208 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 63 7 3 4 1 29 13 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4217 ordered_query0472 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1173 (by decide +kernel) )) scalar065_10)

theorem coefficient_0257_0560 :
    rowColumnCheck integerGrams directData pair0257 560 = true :=
  row_decoded_column integerGrams directData pair0257 pair0560 560 pair_query0560.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0257 pair0560 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0257
    pair0560 3 62 8 60 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0257.permutations pair_query0560.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0257 pair0560 257 560 212 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0257 pair_query0560 holo_map212
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 8 60 62 196 2 1 7 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0209 ordered_query4082 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 60 8 62 16 1 3 5 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0261 ordered_query0598 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 8 60 3 16 1 15 13 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query4162
    ordered_query4023 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0613 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 60 8 3 196 2 16 10 28
    1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query4214 ordered_query0539 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0458
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0257_0617 :
    rowColumnCheck integerGrams directData pair0257 617 = true :=
  row_decoded_column integerGrams directData pair0257 pair0617 617 pair_query0617.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0257 pair0617 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0257 pair0617 3 62 9 59 0 0 0 0 0 pair_query0257.permutations pair_query0617.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0257 pair0617 257 617 212 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0257 pair_query0617 holo_map212 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 9
    59 62 204 2 9 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0210 ordered_query4015 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0259 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 59 9 62 24 2 9 3 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0260 ordered_query0665 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0255 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 9 59 3 24 2 12 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4163 ordered_query3956
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0354 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 59 9 3 204 2 16 18 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4213 ordered_query0606 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0466 (by decide +kernel) )) scalar065_10)

theorem coefficient_0257_0673 :
    rowColumnCheck integerGrams directData pair0257 673 = true :=
  row_decoded_column integerGrams directData pair0257 pair0673 673 pair_query0673.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0257 pair0673 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0257 pair0673 3 62 10 58 0 0 0 0 0 pair_query0257.permutations pair_query0673.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0257 pair0673 257 673 212 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0257 pair_query0673 holo_map212 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 10
    58 62 76 2 9 7 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0211 ordered_query3948 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0259 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 58 10 62 152 2 9 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0259 ordered_query0732 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0255 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 10 58 3 152 2 12 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4164 ordered_query3889 First066Data.first066_mixed_map152
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0354 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 58 10 3 76 2 16 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4212
    ordered_query0673 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0466 (by decide +kernel) )) scalar065_10)

theorem coefficient_0257_0728 :
    rowColumnCheck integerGrams directData pair0257 728 = true :=
  row_decoded_column integerGrams directData pair0257 pair0728 728 pair_query0728.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0257 pair0728 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0257
    pair0728 3 62 11 57 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0257.permutations pair_query0728.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0257 pair0728 257 728 212 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0257 pair_query0728 holo_map212
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 11 57 62 68 1 3 9 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0212 ordered_query3881 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 57 11 62 144 2 1 3 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0258 ordered_query0799 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 11 57 3 144 2 12 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query4165
    ordered_query3822 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0346 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 57 11 3 68 1 19 13 40
    1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query4211 ordered_query0740 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0773
    (by decide +kernel) )) scalar030_03)

theorem coefficient_0257_0946 :
    rowColumnCheck integerGrams directData pair0257 946 = true :=
  row_decoded_column integerGrams directData pair0257 pair0946 946 pair_query0946.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0257 pair0946 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0257 pair0946 3 62 15 61 0 0 0 0 0 pair_query0257.permutations pair_query0946.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0257 pair0946 257 946 212 3 0 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0257 pair_query0946 holo_map212 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 15
    61 62 64 1 3 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0216 ordered_query4149 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0159 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 61 15 62 148 3 0 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0262 ordered_query1067 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 15 61 3 148 3 12 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4169 ordered_query4090 mixed_map148 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 61 15 3 64 1 29 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4215 ordered_query1008 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1173 (by decide +kernel) )) scalar065_10)

theorem coefficient_0257_1912 :
    rowColumnCheck integerGrams directData pair0257 1912 = true :=
  row_decoded_column integerGrams directData pair0257 pair1912 1912 pair_query1912.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0257 pair1912 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0257 pair1912 3 62 40 52 0 0 0 0 0 pair_query0257.permutations pair_query1912.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0257 pair1912 257 1912 212 3 0 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0257 pair_query1912 holo_map212 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    40 52 62 1 1 3 25 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0241 ordered_query3546 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0145 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 52 40 62 213 3 0 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0253 ordered_query2742 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 40 52 3 213 3 17 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4194 ordered_query3487 mixed_map213 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 52 40 3 1 1 35 13 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4206 ordered_query2683
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1413 (by decide +kernel) )) scalar065_10)

theorem coefficient_0257_1961 :
    rowColumnCheck integerGrams directData pair0257 1961 = true :=
  row_decoded_column integerGrams directData pair0257 pair1961 1961 pair_query1961.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0257 pair1961 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0257 pair1961 3 62 42 50 0 0 0 0 0 pair_query0257.permutations pair_query1961.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0257 pair1961 257 1961 212 3 0 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0257 pair_query1961 holo_map212 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    42 50 62 197 3 0 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0243 ordered_query3412 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0014 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 50 42 62 17 1 3 25 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0251 ordered_query2876 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0145 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 42 50 3 17 1 35 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4196 ordered_query3353
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1413 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 50 42 3 197 3 17 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4204 ordered_query2817 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) )) scalar065_10)

theorem coefficient_0258_0258 :
    rowColumnCheck integerGrams directData pair0258 258 = true :=
  row_decoded_column integerGrams directData pair0258 pair0258 258 pair_query0258.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0258 pair0258 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0258 pair0258 3 63 3 63 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0258.permutations
    pair_query0258.permutations (row_hnum_of_cached_queries integerGrams directData pair0258 pair0258 258 258 208 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0258
    pair_query0258 holo_map208 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 63 63 0 0 3 63 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0204 ordered_query4284 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0264 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 63 3 63 208 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0264 ordered_query0264 mixed_map208 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 3 63 3 208 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query4224 ordered_query4224 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63
    63 3 3 0 0 63 3 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query4284 ordered_query0204 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_4224 (by decide +kernel) )) scalar030_06)

theorem coefficient_0258_0503 :
    rowColumnCheck integerGrams directData pair0258 503 = true :=
  row_decoded_column integerGrams directData pair0258 pair0503 503 pair_query0503.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0258 pair0503 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0258 pair0503 3 63 7 62 0 0 0 0 0 pair_query0258.permutations pair_query0503.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0258 pair0503 258 503 208 3 0 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0258 pair_query0503 holo_map208 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 7
    62 63 4 1 3 29 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0208 ordered_query4217 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0149 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 62 7 63 212 3 0 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0263 ordered_query0532 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0005
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 7 62 3 212 3 13 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4228 ordered_query4157 mixed_map212 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 62 7 3 4 1 39 13 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4283 ordered_query0472 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1573 (by decide +kernel) )) scalar065_10)

theorem coefficient_0258_0732 :
    rowColumnCheck integerGrams directData pair0258 732 = true :=
  row_decoded_column integerGrams directData pair0258 pair0732 732 pair_query0732.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0258 pair0732 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0258 pair0732 3 63 11 61 0 0 0 0 0 pair_query0258.permutations pair_query0732.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0258 pair0732 258 732 208 3 0 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0258 pair_query0732 holo_map208 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 11
    61 63 68 1 3 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0212 ordered_query4150 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0149 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 61 11 63 148 3 0 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0262 ordered_query0800 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 11 61 3 148 3 13 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4232 ordered_query4090 mixed_map148 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 61 11 3 68 1 39 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4282 ordered_query0740 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1573 (by decide +kernel) )) scalar065_10)

theorem coefficient_0258_0786 :
    rowColumnCheck integerGrams directData pair0258 786 = true :=
  row_decoded_column integerGrams directData pair0258 pair0786 786 pair_query0786.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0258 pair0786 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0258
    pair0786 3 63 12 60 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0258.permutations pair_query0786.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0258 pair0786 258 786 208 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0258 pair_query0786 holo_map208
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 12 60 63 192 2 1 7 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0213 ordered_query4083 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 60 12 63 16 1 3 6 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0261 ordered_query0867 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 12 60 3 16 1 16 13 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query4233
    ordered_query4023 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0653 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 60 12 3 192 2 16 10
    28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query4281 ordered_query0807 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0458
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0258_0839 :
    rowColumnCheck integerGrams directData pair0258 839 = true :=
  row_decoded_column integerGrams directData pair0258 pair0839 839 pair_query0839.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0258 pair0839 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0258 pair0839 3 63 13 59 0 0 0 0 0 pair_query0258.permutations pair_query0839.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0258 pair0839 258 839 208 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0258 pair_query0839 holo_map208 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 13
    59 63 200 2 9 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0214 ordered_query4016 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0259 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 59 13 63 24 2 9 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0260 ordered_query0934 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0256 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 13 59 3 24 2 13 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4234 ordered_query3956
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0382 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 59 13 3 200 2 16 18 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4280 ordered_query0874 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0466 (by decide +kernel) )) scalar065_10)

theorem coefficient_0258_0891 :
    rowColumnCheck integerGrams directData pair0258 891 = true :=
  row_decoded_column integerGrams directData pair0258 pair0891 891 pair_query0891.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0258 pair0891 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0258 pair0891 3 63 14 58 0 0 0 0 0 pair_query0258.permutations pair_query0891.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0258 pair0891 258 891 208 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0258 pair_query0891 holo_map208 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 14
    58 63 72 2 9 7 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0215 ordered_query3949 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0259 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 58 14 63 152 2 9 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0259 ordered_query1001 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0256 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 14 58 3 152 2 13 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4235 ordered_query3889 First066Data.first066_mixed_map152
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0382 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 58 14 3 72 2 16 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4279
    ordered_query0941 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0466 (by decide +kernel) )) scalar065_10)

theorem coefficient_0258_0942 :
    rowColumnCheck integerGrams directData pair0258 942 = true :=
  row_decoded_column integerGrams directData pair0258 pair0942 942 pair_query0942.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0258 pair0942 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0258
    pair0942 3 63 15 57 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0258.permutations pair_query0942.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0258 pair0942 258 942 208 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0258 pair_query0942 holo_map208
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 15 57 63 64 1 3 9 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0216 ordered_query3882 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 57 15 63 144 2 1 4 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0258 ordered_query1068 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 15 57 3 144 2 13 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query4236
    ordered_query3822 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0374 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 57 15 3 64 1 19 13 40
    1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query4278 ordered_query1008 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0773
    (by decide +kernel) )) scalar030_03)

theorem coefficient_0258_1913 :
    rowColumnCheck integerGrams directData pair0258 1913 = true :=
  row_decoded_column integerGrams directData pair0258 pair1913 1913 pair_query1913.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0258 pair1913 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0258 pair1913 3 63 40 53 0 0 0 0 0 pair_query0258.permutations pair_query1913.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0258 pair1913 258 1913 208 3 0 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0258 pair_query1913 holo_map208 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    40 53 63 1 1 3 26 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0241 ordered_query3614 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0146 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 53 40 63 209 3 0 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0254 ordered_query2743 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 40 53 3 209 3 17 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4261 ordered_query3554 mixed_map209 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 53 40 3 1 1 36 13 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4274 ordered_query2683
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1453 (by decide +kernel) )) scalar065_10)

theorem coefficient_0258_1985 :
    rowColumnCheck integerGrams directData pair0258 1985 = true :=
  row_decoded_column integerGrams directData pair0258 pair1985 1985 pair_query1985.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0258 pair1985 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0258 pair1985 3 63 43 50 0 0 0 0 0 pair_query0258.permutations pair_query1985.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0258 pair1985 258 1985 208 3 0 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0258 pair_query1985 holo_map208 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    43 50 63 193 3 0 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0244 ordered_query3413 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0014 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 50 43 63 17 1 3 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0251 ordered_query2944 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 43 50 3 17 1 36 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4264 ordered_query3353
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1453 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 50 43 3 193 3 17 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4271 ordered_query2884 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) )) scalar065_10)

theorem coefficient_0259_0259 :
    rowColumnCheck integerGrams directData pair0259 259 = true :=
  row_decoded_column integerGrams directData pair0259 pair0259 259 pair_query0259.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0259 pair0259 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0259 pair0259 3 64 3 64 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0259.permutations
    pair_query0259.permutations (row_hnum_of_cached_queries integerGrams directData pair0259 pair0259 259 259 146 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0259
    pair_query0259 holo_map146 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 64 64 0 0 3 64 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0204 ordered_query4352 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0265 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 64 3 64 146 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0265 ordered_query0265 First066Data.first066_mixed_map146
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 3 64 3 146 3 11 11 18 1 1 64675141289472036797976301800
    64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query4291 ordered_query4291 First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 64 64 3 3 0 0 64 3 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query4352 ordered_query0204
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4291 (by decide +kernel) )) scalar030_06)

theorem coefficient_0259_0996 :
    rowColumnCheck integerGrams directData pair0259 996 = true :=
  row_decoded_column integerGrams directData pair0259 pair0996 996 pair_query0996.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0259 pair0996 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0259
    pair0996 3 64 16 60 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0259.permutations pair_query0996.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0259 pair0996 259 996 146 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0259 pair_query0996 holo_map146
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 16 60 64 130 2 1 7 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0217 ordered_query4084 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 60 16 64 16 1 3 7 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0261 ordered_query1136 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 16 60 3 16 1 17 13 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query4304
    ordered_query4023 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0693 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 60 16 3 130 2 16 10
    28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query4348 ordered_query1075 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0458
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0259_1045 :
    rowColumnCheck integerGrams directData pair0259 1045 = true :=
  row_decoded_column integerGrams directData pair0259 pair1045 1045 pair_query1045.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0259 pair1045 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0259 pair1045 3 64 17 59 0 0 0 0 0 pair_query0259.permutations pair_query1045.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0259 pair1045 259 1045 146 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0259 pair_query1045 holo_map146 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    17 59 64 138 2 9 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0218 ordered_query4017 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0259 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 59 17 64 24 2 9 5 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0260 ordered_query1203 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0257 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 17 59 3 24 2 14 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4305 ordered_query3956
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0410 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 59 17 3 138 2 16 18 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4347 ordered_query1142 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0466 (by decide +kernel) )) scalar065_10)

theorem coefficient_0259_1093 :
    rowColumnCheck integerGrams directData pair0259 1093 = true :=
  row_decoded_column integerGrams directData pair0259 pair1093 1093 pair_query1093.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0259 pair1093 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0259 pair1093 3 64 18 58 0 0 0 0 0 pair_query0259.permutations pair_query1093.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0259 pair1093 259 1093 146 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0259 pair_query1093 holo_map146 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    18 58 64 10 2 9 7 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0219 ordered_query3950 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0259 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 58 18 64 152 2 9 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0259 ordered_query1270 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0257 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 18 58 3 152 2 14 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4306 ordered_query3889
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0410 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 58 18 3 10 2 16 18 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4346 ordered_query1209 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0466 (by decide +kernel) )) scalar065_10)

theorem coefficient_0259_1140 :
    rowColumnCheck integerGrams directData pair0259 1140 = true :=
  row_decoded_column integerGrams directData pair0259 pair1140 1140 pair_query1140.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0259 pair1140 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0259
    pair1140 3 64 19 57 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0259.permutations pair_query1140.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0259 pair1140 259 1140 146 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0259 pair_query1140 holo_map146
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 19 57 64 2 1 3 9 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0220 ordered_query3883 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 57
    19 64 144 2 1 5 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0258 ordered_query1337 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 19 57 3 144 2 14 10 28 1 1 664548466124866358826300510 664548466124866358826300510
    IntegerQuarticData.mixed2 ordered_query4307 ordered_query3822 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0402 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 64 57 19 3 2 1 19 13 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query4345 ordered_query1276 First066Data.first066_mixed_map002
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0773 (by decide +kernel) )) scalar030_03)

theorem coefficient_0259_1457 :
    rowColumnCheck integerGrams directData pair0259 1457 = true :=
  row_decoded_column integerGrams directData pair0259 pair1457 1457 pair_query1457.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0259 pair1457 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0259 pair1457 3 64 26 66 0 0 0 0 0 pair_query0259.permutations pair_query1457.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0259 pair1457 259 1457 146 3 0 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0259 pair_query1457 holo_map146 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 26
    66 64 34 1 3 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0227 ordered_query4486 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0159 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 66 26 64 176 3 0 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0267 ordered_query1806 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 26 66 3 176 3 13 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4314 ordered_query4425
    First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 66 26 3 34 1 29 13 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4354 ordered_query1745 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1173 (by decide +kernel) )) scalar065_10)

theorem coefficient_0259_1715 :
    rowColumnCheck integerGrams directData pair0259 1715 = true :=
  row_decoded_column integerGrams directData pair0259 pair1715 1715 pair_query1715.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0259 pair1715 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0259 pair1715 3 64 33 65 0 0 0 0 0 pair_query0259.permutations pair_query1715.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0259 pair1715 259 1715 146 3 0 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0259 pair_query1715 holo_map146 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 33
    65 64 32 1 3 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0234 ordered_query4419 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0149 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 65 33 64 178 3 0 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0266 ordered_query2275 First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 33 65 3 178 3 12 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4321 ordered_query4358
    First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 65 33 3 32 1 39 13 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4353 ordered_query2214 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1573 (by decide +kernel) )) scalar065_10)

theorem coefficient_0259_1914 :
    rowColumnCheck integerGrams directData pair0259 1914 = true :=
  row_decoded_column integerGrams directData pair0259 pair1914 1914 pair_query1914.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0259 pair1914 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0259 pair1914 3 64 40 54 0 0 0 0 0 pair_query0259.permutations pair_query1914.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0259 pair1914 259 1914 146 3 0 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0259 pair_query1914 holo_map146 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    40 54 64 1 1 3 27 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0241 ordered_query3682 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0147 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 54 40 64 147 3 0 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0255 ordered_query2744 mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 40 54 3 147 3 17 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4328 ordered_query3621 mixed_map147 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 54 40 3 1 1 37 13 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4342 ordered_query2683
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1493 (by decide +kernel) )) scalar065_10)

theorem coefficient_0259_2008 :
    rowColumnCheck integerGrams directData pair0259 2008 = true :=
  row_decoded_column integerGrams directData pair0259 pair2008 2008 pair_query2008.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0259 pair2008 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0259 pair2008 3 64 44 50 0 0 0 0 0 pair_query0259.permutations pair_query2008.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0259 pair2008 259 2008 146 3 0 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0259 pair_query2008 holo_map146 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    44 50 64 131 3 0 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0245 ordered_query3414 mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0014 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 50 44 64 17 1 3 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0251 ordered_query3012 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0147 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 44 50 3 17 1 37 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4332 ordered_query3353
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1493 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 50 44 3 131 3 17 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4338 ordered_query2951 mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) )) scalar065_10)

theorem coefficient_0260_0260 :
    rowColumnCheck integerGrams directData pair0260 260 = true :=
  row_decoded_column integerGrams directData pair0260 pair0260 260 pair_query0260.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0260 pair0260 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0260 pair0260 3 65 3 65 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0260.permutations
    pair_query0260.permutations (row_hnum_of_cached_queries integerGrams directData pair0260 pair0260 260 260 178 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0260
    pair_query0260 holo_map178 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 65 65 0 0 3 65 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0204 ordered_query4420 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0266 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 65 3 65 178 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0266 ordered_query0266 First066Data.first066_mixed_map178
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 3 65 3 178 3 11 11 18 1 1 64675141289472036797976301800
    64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query4358 ordered_query4358 First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 65 65 3 3 0 0 65 3 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query4420 ordered_query0204
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4358 (by decide +kernel) )) scalar030_06)

theorem coefficient_0260_1149 :
    rowColumnCheck integerGrams directData pair0260 1149 = true :=
  row_decoded_column integerGrams directData pair0260 pair1149 1149 pair_query1149.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0260 pair1149 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0260 pair1149 3 65 19 66 0 0 0 0 0 pair_query0260.permutations pair_query1149.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0260 pair1149 260 1149 178 3 0 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0260 pair_query1149 holo_map178 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    19 66 65 2 1 3 39 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0220 ordered_query4487 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0159 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 66 19 65 176 3 0 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0267 ordered_query1338 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 19 66 3 176 3 12 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4374 ordered_query4425
    First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 66 19 3 2 1 29 13 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4421 ordered_query1276 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1173 (by decide +kernel) )) scalar065_10)

theorem coefficient_0260_1325 :
    rowColumnCheck integerGrams directData pair0260 1325 = true :=
  row_decoded_column integerGrams directData pair0260 pair1325 1325 pair_query1325.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0260 pair1325 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0260
    pair1325 3 65 23 60 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0260.permutations pair_query1325.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0260 pair1325 260 1325 178 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0260 pair_query1325 holo_map178
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 23 60 65 162 2 1 7 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0224 ordered_query4085 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 60 23 65 16 1 3 8 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0261 ordered_query1606 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 23 60 3 16 1 18 13 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query4378
    ordered_query4023 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0733 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 60 23 3 162 2 16 10
    28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query4415 ordered_query1544 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0458
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0260_1367 :
    rowColumnCheck integerGrams directData pair0260 1367 = true :=
  row_decoded_column integerGrams directData pair0260 pair1367 1367 pair_query1367.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0260 pair1367 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0260 pair1367 3 65 24 59 0 0 0 0 0 pair_query0260.permutations pair_query1367.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0260 pair1367 260 1367 178 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0260 pair_query1367 holo_map178 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    24 59 65 170 2 9 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0225 ordered_query4018 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0259 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 59 24 65 24 2 9 6 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0260 ordered_query1673 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0258 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 24 59 3 24 2 15 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4379 ordered_query3956
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0438 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 59 24 3 170 2 16 18 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4414 ordered_query1611 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0466 (by decide +kernel) )) scalar065_10)

theorem coefficient_0260_1408 :
    rowColumnCheck integerGrams directData pair0260 1408 = true :=
  row_decoded_column integerGrams directData pair0260 pair1408 1408 pair_query1408.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0260 pair1408 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0260 pair1408 3 65 25 58 0 0 0 0 0 pair_query0260.permutations pair_query1408.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0260 pair1408 260 1408 178 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0260 pair_query1408 holo_map178 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    25 58 65 42 2 9 7 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0226 ordered_query3951 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0259 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 58 25 65 152 2 9 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0259 ordered_query1740 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0258 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 25 58 3 152 2 15 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4380 ordered_query3889
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0438 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 58 25 3 42 2 16 18 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4413 ordered_query1678 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0466 (by decide +kernel) )) scalar065_10)

theorem coefficient_0260_1448 :
    rowColumnCheck integerGrams directData pair0260 1448 = true :=
  row_decoded_column integerGrams directData pair0260 pair1448 1448 pair_query1448.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0260 pair1448 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0260
    pair1448 3 65 26 57 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0260.permutations pair_query1448.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0260 pair1448 260 1448 178 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0260 pair_query1448 holo_map178
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 26 57 65 34 1 3 9 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0227 ordered_query3884 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 57
    26 65 144 2 1 6 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0258 ordered_query1807 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 26 57 3 144 2 15 10 28 1 1 664548466124866358826300510 664548466124866358826300510
    IntegerQuarticData.mixed2 ordered_query4381 ordered_query3822 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0430 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 65 57 26 3 34 1 19 13 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query4412 ordered_query1745 First066Data.first066_mixed_map034
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0773 (by decide +kernel) )) scalar030_03)

theorem coefficient_0260_1714 :
    rowColumnCheck integerGrams directData pair0260 1714 = true :=
  row_decoded_column integerGrams directData pair0260 pair1714 1714 pair_query1714.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0260 pair1714 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0260 pair1714 3 65 33 64 0 0 0 0 0 pair_query0260.permutations pair_query1714.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0260 pair1714 260 1714 178 3 0 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0260 pair_query1714 holo_map178 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    33 64 65 32 1 3 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0234 ordered_query4353 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0159 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 64 33 65 146 3 0 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0265 ordered_query2276 First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 33 64 3 146 3 12 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4388 ordered_query4291
    First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 64 33 3 32 1 29 13 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4419 ordered_query2214 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1173 (by decide +kernel) )) scalar065_10)

theorem coefficient_0260_1915 :
    rowColumnCheck integerGrams directData pair0260 1915 = true :=
  row_decoded_column integerGrams directData pair0260 pair1915 1915 pair_query1915.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0260 pair1915 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0260 pair1915 3 65 40 55 0 0 0 0 0 pair_query0260.permutations pair_query1915.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0260 pair1915 260 1915 178 3 0 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0260 pair_query1915 holo_map178 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    40 55 65 1 1 3 28 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0241 ordered_query3750 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0148 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 55 40 65 179 3 0 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0256 ordered_query2745 mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 40 55 3 179 3 17 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4395 ordered_query3688 mixed_map179 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 55 40 3 1 1 38 13 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4410 ordered_query2683
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1533 (by decide +kernel) )) scalar065_10)

theorem coefficient_0260_2030 :
    rowColumnCheck integerGrams directData pair0260 2030 = true :=
  row_decoded_column integerGrams directData pair0260 pair2030 2030 pair_query2030.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0260 pair2030 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0260 pair2030 3 65 45 50 0 0 0 0 0 pair_query0260.permutations pair_query2030.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0260 pair2030 260 2030 178 3 0 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0260 pair_query2030 holo_map178 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    45 50 65 163 3 0 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0246 ordered_query3415 mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0014 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 50 45 65 17 1 3 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0251 ordered_query3080 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0148 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 45 50 3 17 1 38 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4400 ordered_query3353
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1533 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 50 45 3 163 3 17 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4405 ordered_query3018 mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) )) scalar065_10)

theorem coefficient_0261_0261 :
    rowColumnCheck integerGrams directData pair0261 261 = true :=
  row_decoded_column integerGrams directData pair0261 pair0261 261 pair_query0261.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0261 pair0261 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0261 pair0261 3 66 3 66 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0261.permutations
    pair_query0261.permutations (row_hnum_of_cached_queries integerGrams directData pair0261 pair0261 261 261 176 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0261
    pair_query0261 holo_map176 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 66 66 0 0 3 66 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0204 ordered_query4488 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0267 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 66 3 66 176 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0267 ordered_query0267 First066Data.first066_mixed_map176
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 3 66 3 176 3 11 11 18 1 1 64675141289472036797976301800
    64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query4425 ordered_query4425 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 66 66 3 3 0 0 66 3 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query4488 ordered_query0204
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4425 (by decide +kernel) )) scalar030_06)

theorem coefficient_0261_1148 :
    rowColumnCheck integerGrams directData pair0261 1148 = true :=
  row_decoded_column integerGrams directData pair0261 pair1148 1148 pair_query1148.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0261 pair1148 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0261 pair1148 3 66 19 65 0 0 0 0 0 pair_query0261.permutations pair_query1148.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0261 pair1148 261 1148 176 3 0 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0261 pair_query1148 holo_map176 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    19 65 66 2 1 3 29 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0220 ordered_query4421 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0149 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 65 19 66 178 3 0 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0266 ordered_query1339 First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 19 65 3 178 3 13 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4441 ordered_query4358
    First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 65 19 3 2 1 39 13 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4487 ordered_query1276 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1573 (by decide +kernel) )) scalar065_10)

theorem coefficient_0261_1455 :
    rowColumnCheck integerGrams directData pair0261 1455 = true :=
  row_decoded_column integerGrams directData pair0261 pair1455 1455 pair_query1455.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0261 pair1455 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0261 pair1455 3 66 26 64 0 0 0 0 0 pair_query0261.permutations pair_query1455.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0261 pair1455 261 1455 176 3 0 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0261 pair_query1455 holo_map176 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    26 64 66 34 1 3 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0227 ordered_query4354 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0149 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 64 26 66 146 3 0 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0265 ordered_query1808 First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 26 64 3 146 3 13 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4448 ordered_query4291
    First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 64 26 3 34 1 39 13 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4486 ordered_query1745 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1573 (by decide +kernel) )) scalar065_10)

theorem coefficient_0261_1605 :
    rowColumnCheck integerGrams directData pair0261 1605 = true :=
  row_decoded_column integerGrams directData pair0261 pair1605 1605 pair_query1605.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0261 pair1605 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0261
    pair1605 3 66 30 60 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0261.permutations pair_query1605.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0261 pair1605 261 1605 176 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0261 pair_query1605 holo_map176
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 30 60 66 160 2 1 7 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0231 ordered_query4086 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 60
    30 66 16 1 3 9 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0261 ordered_query2076 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 30 60 3 16 1 19 13 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950)
    IntegerQuarticData.mixed1 ordered_query4452 ordered_query4023 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0773 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 66 60 30 3 160 2 16 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query4482 ordered_query2013 First066Data.first066_mixed_map160
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0458 (by decide +kernel) )) scalar030_04)

theorem coefficient_0261_1640 :
    rowColumnCheck integerGrams directData pair0261 1640 = true :=
  row_decoded_column integerGrams directData pair0261 pair1640 1640 pair_query1640.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0261 pair1640 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0261 pair1640 3 66 31 59 0 0 0 0 0 pair_query0261.permutations pair_query1640.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0261 pair1640 261 1640 176 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0261 pair_query1640 holo_map176 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    31 59 66 168 2 9 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0232 ordered_query4019 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0259 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 59 31 66 24 2 9 7 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0260 ordered_query2143 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0259 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 31 59 3 24 2 16 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4453 ordered_query3956
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0466 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 59 31 3 168 2 16 18 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4481 ordered_query2080 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0466 (by decide +kernel) )) scalar065_10)

theorem coefficient_0261_1674 :
    rowColumnCheck integerGrams directData pair0261 1674 = true :=
  row_decoded_column integerGrams directData pair0261 pair1674 1674 pair_query1674.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0261 pair1674 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0261 pair1674 3 66 32 58 0 0 0 0 0 pair_query0261.permutations pair_query1674.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0261 pair1674 261 1674 176 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0261 pair_query1674 holo_map176 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    32 58 66 40 2 9 7 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0233 ordered_query3952 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0259 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 58 32 66 152 2 9 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0259 ordered_query2210 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0259 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 32 58 3 152 2 16 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4454 ordered_query3889
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0466 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 58 32 3 40 2 16 18 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4480 ordered_query2147 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0466 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
