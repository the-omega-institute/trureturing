/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First003/Proofs/ColumnBatches/Batch003
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First003/Proofs/ColumnBatches/Batch003.coefficient_0209_1848
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Entries003Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Entries006Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Entries007Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Entries010Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0209_1848 :
    rowColumnCheck integerGrams directData pair0209 1848 = true :=
  row_decoded_column integerGrams directData pair0209 pair1848 1848 pair_query1848.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0209 pair1848 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0209 pair1848 3 14 38 43 0 0 0 0 0 pair_query0209.permutations pair_query1848.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0209 pair1848 209 1848 72 2 9 5 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0209 pair_query1848 holo_map072 holo_dim2 holo_nums2 entry_holo2_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 38
    43 14 137 2 9 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0239 ordered_query2895 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0265 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 43 38 14 193 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0244 ordered_query2560 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 38 43 3 193 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0976 ordered_query2884 mixed_map193 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 43 38 3 137 2 4 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0981 ordered_query2549 mixed_map137
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0130 (by decide +kernel) )) scalar065_10)

theorem coefficient_0209_2093 :
    rowColumnCheck integerGrams directData pair0209 2093 = true :=
  row_decoded_column integerGrams directData pair0209 pair2093 2093 pair_query2093.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0209 pair2093 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0209 pair2093 3 14 48 53 0 0 0 0 0 pair_query0209.permutations pair_query2093.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0209 pair2093 209 2093 72 2 9 6 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0209 pair_query2093 holo_map072 holo_dim2 holo_nums2 entry_holo2_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 48
    53 14 153 2 9 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0249 ordered_query3565 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0265 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 53 48 14 209 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0254 ordered_query3230 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 48 53 3 209 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0986 ordered_query3554 mixed_map209 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 53 48 3 153 2 4 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0991 ordered_query3219 mixed_map153
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0130 (by decide +kernel) )) scalar065_10)

theorem coefficient_0209_2238 :
    rowColumnCheck integerGrams directData pair0209 2238 = true :=
  row_decoded_column integerGrams directData pair0209 pair2238 2238 pair_query2238.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0209 pair2238 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0209 pair2238 3 14 58 63 0 0 0 0 0 pair_query0209.permutations pair_query2238.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0209 pair2238 209 2238 72 2 9 7 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0209 pair_query2238 holo_map072 holo_dim2 holo_nums2 entry_holo2_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 58
    63 14 152 2 9 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0259 ordered_query4235 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0265 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 63 58 14 208 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0264 ordered_query3900 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 58 63 3 208 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0996 ordered_query4224 mixed_map208 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 63 58 3 152 2 4 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1001 ordered_query3889
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0130 (by decide +kernel) )) scalar065_10)

theorem coefficient_0210_0012 :
    rowColumnCheck integerGrams directData pair0210 12 = true :=
  row_decoded_column integerGrams directData pair0210 pair0012 12 pair_query0012.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0210 pair0012 23865452385123749400000000000 0 4 ((-4375064988034342296894599400) +
    ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0210 pair0012 3 15 0 12 (-4375064988034342296894599400) (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670) pair_query0210.permutations
    pair_query0012.permutations (row_hnum_of_cached_queries integerGrams directData pair0210 pair0012 210 12 64 1 3 0 20 1 1 (-4375064988034342296894599400) (-4375064988034342296894599400) _ _ IntegerQuarticData.holo1 pair_query0210
    pair_query0012 holo_map064 holo_dim1 holo_nums1 entry_holo1_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 0 12 15 128 1 10 3 40 1 1 (-35964312992178502628690843850) (-35964312992178502628690843850)
    IntegerQuarticData.mixed1 ordered_query0201 ordered_query0819 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0403 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    12 0 15 192 2 1 0 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query0213 ordered_query0015 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 0 12 3 192 2 17 10 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query1005
    ordered_query0807 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0486 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 12 0 3 128 1 13 0 40 1 1
    (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1 ordered_query1017 ordered_query0003 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0520
    (by decide +kernel) )) scalar057_05)

theorem coefficient_0210_0079 :
    rowColumnCheck integerGrams directData pair0210 79 = true :=
  row_decoded_column integerGrams directData pair0210 pair0079 79 pair_query0079.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0210 pair0079 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0210 pair0079 3 15 1 13 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0210.permutations
    pair_query0079.permutations (row_hnum_of_cached_queries integerGrams directData pair0210 pair0079 210 79 64 1 3 1 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0210
    pair_query0079 holo_map064 holo_dim1 holo_nums1 entry_holo1_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 1 13 15 136 1 30 23 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0202 ordered_query0886 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1223 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 13 1 15 200 2 9 8 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0214 ordered_query0082 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0260 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 1 13 3 200 2 19 18 28 (-1) (-1) (-42773871995809451815868459910)
    (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query1006 ordered_query0874 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0550 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 13 1 3 136 1 33 20 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query1018 ordered_query0070 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1340 (by decide +kernel) )) scalar057_01)

theorem coefficient_0210_0145 :
    rowColumnCheck integerGrams directData pair0210 145 = true :=
  row_decoded_column integerGrams directData pair0210 pair0145 145 pair_query0145.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0210 pair0145 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0210 pair0145 3 15 2 14 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0210.permutations
    pair_query0145.permutations (row_hnum_of_cached_queries integerGrams directData pair0210 pair0145 210 145 64 1 3 2 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0210
    pair_query0145 holo_map064 holo_dim1 holo_nums1 entry_holo1_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 2 14 15 8 1 30 23 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130)
    IntegerQuarticData.mixed1 ordered_query0203 ordered_query0953 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    14 2 15 72 2 9 8 28 1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0215 ordered_query0149 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0260 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 2 14 3 72 2 19 18 28 1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query1007
    ordered_query0941 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0550 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 14 2 3 8 1 33 20 40 1 1
    (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query1019 ordered_query0137 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1340
    (by decide +kernel) )) scalar057_01)

theorem coefficient_0210_0210 :
    rowColumnCheck integerGrams directData pair0210 210 = true :=
  row_decoded_column integerGrams directData pair0210 pair0210 210 pair_query0210.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0210 pair0210 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0210 pair0210 3 15 3 15 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query0210.permutations
    pair_query0210.permutations (row_hnum_of_cached_queries integerGrams directData pair0210 pair0210 210 210 64 1 3 3 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query0210
    pair_query0210 holo_map064 holo_dim1 holo_nums1 entry_holo1_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 15 15 0 0 3 15 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query0204 ordered_query1020 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0216 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 15 3 15 64 1 3 3 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query0216 ordered_query0216 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 3 15 3 64 1 13 13 40 1 1 61196694236783576917137692000 61196694236783576917137692000
    IntegerQuarticData.mixed1 ordered_query1008 ordered_query1008 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0533 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    15 3 3 0 0 15 3 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query1020 ordered_query0204 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1008 (by decide +kernel) )) scalar057_06)

theorem coefficient_0210_0266 :
    rowColumnCheck integerGrams directData pair0210 266 = true :=
  row_decoded_column integerGrams directData pair0210 pair0266 266 pair_query0266.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0210 pair0266 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0210 pair0266 3 15 4 8 0 0 0 0 0 pair_query0210.permutations pair_query0266.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0210 pair0266 210 266 64 1 3 10 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0210 pair_query0266 holo_map064 holo_dim1 holo_nums1 entry_holo1_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 4
    8 15 132 2 1 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0205 ordered_query0551 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0048 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 8 4 15 196 2 1 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0209 ordered_query0283 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0048
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 4 8 3 196 2 25 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1009 ordered_query0539 mixed_map196 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0710 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 8 4 3 132 2 25 10 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1013 ordered_query0271 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0710 (by decide +kernel) )) scalar065_10)

theorem coefficient_0210_0329 :
    rowColumnCheck integerGrams directData pair0210 329 = true :=
  row_decoded_column integerGrams directData pair0210 pair0329 329 pair_query0329.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0210 pair0329 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0210 pair0329 3 15 5 9 0 0 0 0 0 pair_query0210.permutations pair_query0329.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0210 pair0329 210 329 64 1 3 11 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0210 pair_query0329 holo_map064 holo_dim1 holo_nums1 entry_holo1_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 5
    9 15 140 2 9 22 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0206 ordered_query0618 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0274 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 9 5 15 204 2 9 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0210 ordered_query0350 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0274 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 5 9 3 204 2 27 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1010 ordered_query0606 mixed_map204 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0774 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 9 5 3 140 2 27 18 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1014 ordered_query0338
    mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0774 (by decide +kernel) )) scalar065_10)

theorem coefficient_0210_0391 :
    rowColumnCheck integerGrams directData pair0210 391 = true :=
  row_decoded_column integerGrams directData pair0210 pair0391 391 pair_query0391.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0210 pair0391 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0210 pair0391 3 15 6 10 0 0 0 0 0 pair_query0210.permutations pair_query0391.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0210 pair0391 210 391 64 1 3 12 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0210 pair_query0391 holo_map064 holo_dim1 holo_nums1 entry_holo1_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 6
    10 15 12 2 9 22 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0207 ordered_query0685 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0274 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 10 6 15 76 2 9 22 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0211 ordered_query0417 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0274
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 6 10 3 76 2 27 18 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1011 ordered_query0673 mixed_map076 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0774 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 10 6 3 12 2 27 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1015 ordered_query0405 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0774 (by decide +kernel) )) scalar065_10)

theorem coefficient_0210_0452 :
    rowColumnCheck integerGrams directData pair0210 452 = true :=
  row_decoded_column integerGrams directData pair0210 pair0452 452 pair_query0452.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0210 pair0452 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0210 pair0452 3 15 7 11 0 0 0 0 0 pair_query0210.permutations pair_query0452.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0210 pair0452 210 452 64 1 3 13 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0210 pair_query0452 holo_map064 holo_dim1 holo_nums1 entry_holo1_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 7
    11 15 4 1 3 23 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0208 ordered_query0752 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0143 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 11 7 15 68 1 3 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0212 ordered_query0484 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0143
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 7 11 3 68 1 33 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1012 ordered_query0740 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1333 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 11 7 3 4 1 33 13 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1016 ordered_query0472 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1333 (by decide +kernel) )) scalar065_10)

theorem coefficient_0210_0958 :
    rowColumnCheck integerGrams directData pair0210 958 = true :=
  row_decoded_column integerGrams directData pair0210 pair0958 958 pair_query0958.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0210 pair0958 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0210
    pair0958 3 15 16 22 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0210.permutations pair_query0958.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0210 pair0958 210 958 64 1 3 4 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0210 pair_query0958 holo_map064
    holo_dim1 holo_nums1 entry_holo1_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 16 22 15 130 2 1 13 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0217 ordered_query1489 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 22 16 15 194 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0223 ordered_query1087 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 15 16 22 3 194 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query1021 ordered_query1477 mixed_map194
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 22 16 3 130 2 4 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1027 ordered_query1075 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0122 (by decide +kernel) )) scalar057_04)

theorem coefficient_0210_1151 :
    rowColumnCheck integerGrams directData pair0210 1151 = true :=
  row_decoded_column integerGrams directData pair0210 pair1151 1151 pair_query1151.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0210 pair1151 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0210 pair1151 3 15 20 21 0 0 0 0 0 pair_query0210.permutations pair_query1151.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0210 pair1151 210 1151 64 1 3 14 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0210 pair_query1151 holo_map064 holo_dim1 holo_nums1 entry_holo1_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    20 21 15 134 3 0 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0221 ordered_query1422 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0012 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 21 20 15 198 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0222 ordered_query1355 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 20 21 3 198 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1025 ordered_query1410 mixed_map198 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 21 20 3 134 3 6 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1026 ordered_query1343 mixed_map134
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) )) scalar065_10)

theorem coefficient_0210_1294 :
    rowColumnCheck integerGrams directData pair0210 1294 = true :=
  row_decoded_column integerGrams directData pair0210 pair1294 1294 pair_query1294.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0210 pair1294 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0210
    pair1294 3 15 23 29 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0210.permutations pair_query1294.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0210 pair1294 210 1294 64 1 3 5 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0210 pair_query1294 holo_map064
    holo_dim1 holo_nums1 entry_holo1_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 23 29 15 162 2 1 13 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0224 ordered_query1958 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 29 23 15 226 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0230 ordered_query1556 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 15 23 29 3 226 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query1028 ordered_query1946 mixed_map226
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 29 23 3 162 2 4 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1034 ordered_query1544 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0122 (by decide +kernel) )) scalar057_04)

theorem coefficient_0210_1459 :
    rowColumnCheck integerGrams directData pair0210 1459 = true :=
  row_decoded_column integerGrams directData pair0210 pair1459 1459 pair_query1459.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0210 pair1459 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0210 pair1459 3 15 27 28 0 0 0 0 0 pair_query0210.permutations pair_query1459.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0210 pair1459 210 1459 64 1 3 15 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0210 pair_query1459 holo_map064 holo_dim1 holo_nums1 entry_holo1_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    27 28 15 166 3 0 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0228 ordered_query1891 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0012 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 28 27 15 230 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0229 ordered_query1824 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 27 28 3 230 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1032 ordered_query1879 mixed_map230 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 28 27 3 166 3 6 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1033 ordered_query1812 mixed_map166
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) )) scalar065_10)

theorem coefficient_0210_1581 :
    rowColumnCheck integerGrams directData pair0210 1581 = true :=
  row_decoded_column integerGrams directData pair0210 pair1581 1581 pair_query1581.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0210 pair1581 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0210
    pair1581 3 15 30 36 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0210.permutations pair_query1581.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0210 pair1581 210 1581 64 1 3 6 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0210 pair_query1581 holo_map064
    holo_dim1 holo_nums1 entry_holo1_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 30 36 15 160 2 1 13 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0231 ordered_query2427 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 36
    30 15 224 3 0 7 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0237 ordered_query2025 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 30 36 3 224 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query1035
    ordered_query2415 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 36 30 3 160 2 4 10 28 1 1
    3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1041 ordered_query2013 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0122 (by decide +kernel) )) scalar057_04)

theorem coefficient_0210_1718 :
    rowColumnCheck integerGrams directData pair0210 1718 = true :=
  row_decoded_column integerGrams directData pair0210 pair1718 1718 pair_query1718.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0210 pair1718 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0210 pair1718 3 15 34 35 0 0 0 0 0 pair_query0210.permutations pair_query1718.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0210 pair1718 210 1718 64 1 3 16 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0210 pair_query1718 holo_map064 holo_dim1 holo_nums1 entry_holo1_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    34 35 15 164 3 0 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0235 ordered_query2360 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0012 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 35 34 15 228 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0236 ordered_query2293 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 34 35 3 228 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1039 ordered_query2348 mixed_map228 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 35 34 3 164 3 6 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1040 ordered_query2281 mixed_map164
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) )) scalar065_10)

theorem coefficient_0210_1819 :
    rowColumnCheck integerGrams directData pair0210 1819 = true :=
  row_decoded_column integerGrams directData pair0210 pair1819 1819 pair_query1819.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0210 pair1819 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0210
    pair1819 3 15 37 43 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0210.permutations pair_query1819.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0210 pair1819 210 1819 64 1 3 7 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0210 pair_query1819 holo_map064
    holo_dim1 holo_nums1 entry_holo1_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 37 43 15 129 2 1 13 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0238 ordered_query2896 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 43 37 15 193 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0244 ordered_query2494 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 15 37 43 3 193 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query1042 ordered_query2884 mixed_map193
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 43 37 3 129 2 4 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1048 ordered_query2482 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0122 (by decide +kernel) )) scalar057_04)

theorem coefficient_0210_1928 :
    rowColumnCheck integerGrams directData pair0210 1928 = true :=
  row_decoded_column integerGrams directData pair0210 pair1928 1928 pair_query1928.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0210 pair1928 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0210 pair1928 3 15 41 42 0 0 0 0 0 pair_query0210.permutations pair_query1928.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0210 pair1928 210 1928 64 1 3 17 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0210 pair_query1928 holo_map064 holo_dim1 holo_nums1 entry_holo1_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    41 42 15 133 3 0 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0242 ordered_query2829 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0012 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 42 41 15 197 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0243 ordered_query2762 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 41 42 3 197 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1046 ordered_query2817 mixed_map197 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 42 41 3 133 3 6 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1047 ordered_query2750 mixed_map133
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) )) scalar065_10)

theorem coefficient_0210_2074 :
    rowColumnCheck integerGrams directData pair0210 2074 = true :=
  row_decoded_column integerGrams directData pair0210 pair2074 2074 pair_query2074.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0210 pair2074 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0210
    pair2074 3 15 47 53 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0210.permutations pair_query2074.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0210 pair2074 210 2074 64 1 3 8 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0210 pair_query2074 holo_map064
    holo_dim1 holo_nums1 entry_holo1_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 47 53 15 145 2 1 13 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0248 ordered_query3566 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 53 47 15 209 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0254 ordered_query3164 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 15 47 53 3 209 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query1052 ordered_query3554 mixed_map209
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 53 47 3 145 2 4 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1058 ordered_query3152 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0122 (by decide +kernel) )) scalar057_04)

theorem coefficient_0210_2143 :
    rowColumnCheck integerGrams directData pair0210 2143 = true :=
  row_decoded_column integerGrams directData pair0210 pair2143 2143 pair_query2143.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0210 pair2143 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0210 pair2143 3 15 51 52 0 0 0 0 0 pair_query0210.permutations pair_query2143.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0210 pair2143 210 2143 64 1 3 18 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0210 pair_query2143 holo_map064 holo_dim1 holo_nums1 entry_holo1_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    51 52 15 149 3 0 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0252 ordered_query3499 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0012 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 52 51 15 213 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0253 ordered_query3432 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 51 52 3 213 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1056 ordered_query3487 mixed_map213 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 52 51 3 149 3 6 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1057 ordered_query3420 mixed_map149
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) )) scalar065_10)

theorem coefficient_0210_2229 :
    rowColumnCheck integerGrams directData pair0210 2229 = true :=
  row_decoded_column integerGrams directData pair0210 pair2229 2229 pair_query2229.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0210 pair2229 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0210
    pair2229 3 15 57 63 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0210.permutations pair_query2229.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0210 pair2229 210 2229 64 1 3 9 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0210 pair_query2229 holo_map064
    holo_dim1 holo_nums1 entry_holo1_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 57 63 15 144 2 1 13 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0258 ordered_query4236 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 63
    57 15 208 3 0 7 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0264 ordered_query3834 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 57 63 3 208 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query1062
    ordered_query4224 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 63 57 3 144 2 4 10 28 1 1
    3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1068 ordered_query3822 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0122 (by decide +kernel) )) scalar057_04)

theorem coefficient_0210_2258 :
    rowColumnCheck integerGrams directData pair0210 2258 = true :=
  row_decoded_column integerGrams directData pair0210 pair2258 2258 pair_query2258.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0210 pair2258 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0210 pair2258 3 15 61 62 0 0 0 0 0 pair_query0210.permutations pair_query2258.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0210 pair2258 210 2258 64 1 3 19 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0210 pair_query2258 holo_map064 holo_dim1 holo_nums1 entry_holo1_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    61 62 15 148 3 0 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0262 ordered_query4169 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0012 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 62 61 15 212 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0263 ordered_query4102 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 61 62 3 212 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1066 ordered_query4157 mixed_map212 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 62 61 3 148 3 6 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1067 ordered_query4090 mixed_map148
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) )) scalar065_10)

theorem coefficient_0211_0019 :
    rowColumnCheck integerGrams directData pair0211 19 = true :=
  row_decoded_column integerGrams directData pair0211 pair0019 19 pair_query0019.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0211 pair0019 23865452385123749400000000000 0 4 (67398836537597635182308316120 +
    ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0211 pair0019 3 16 0 19 67398836537597635182308316120 (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110) pair_query0211.permutations
    pair_query0019.permutations (row_hnum_of_cached_queries integerGrams directData pair0211 pair0019 211 19 130 2 1 0 14 1 1 67398836537597635182308316120 67398836537597635182308316120 _ _ IntegerQuarticData.holo2 pair_query0211
    pair_query0019 holo_map130 holo_dim2 holo_nums2 entry_holo2_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 0 19 16 128 1 10 14 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query0201 ordered_query1289 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0414 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    19 0 16 2 1 3 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query0220 ordered_query0016 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 0 19 3 2 1 10 13 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query1072 ordered_query1276 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0413 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 16 19 0 3 128 1 4 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query1091 ordered_query0003 mixed_map128 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0160 (by decide +kernel) )) scalar030_05)

theorem coefficient_0211_0084 :
    rowColumnCheck integerGrams directData pair0211 84 = true :=
  row_decoded_column integerGrams directData pair0211 pair0084 84 pair_query0084.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0211 pair0084 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0211 pair0084 3 16 1 18 0 0 0 0 0 pair_query0211.permutations pair_query0084.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0211 pair0084 211 84 130 2 1 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0211 pair_query0084 holo_map130 holo_dim2 holo_nums2 entry_holo2_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 1
    18 16 136 1 30 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0202 ordered_query1222 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1214 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 18 1 16 10 2 9 1 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0219 ordered_query0083 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0253 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 1 18 3 10 2 10 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1073 ordered_query1209 mixed_map010 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 18 1 3 136 1 4 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1090 ordered_query0070 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0180 (by decide +kernel) )) scalar065_10)

theorem coefficient_0211_0148 :
    rowColumnCheck integerGrams directData pair0211 148 = true :=
  row_decoded_column integerGrams directData pair0211 pair0148 148 pair_query0148.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0211 pair0148 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0211 pair0148 3 16 2 17 0 0 0 0 0 pair_query0211.permutations pair_query0148.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0211 pair0148 211 148 130 2 1 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0211 pair_query0148 holo_map130 holo_dim2 holo_nums2 entry_holo2_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 2
    17 16 8 1 30 14 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0203 ordered_query1155 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1214 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 17 2 16 138 2 9 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0218 ordered_query0150 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0253
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 2 17 3 138 2 10 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1074 ordered_query1142 mixed_map138 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 17 2 3 8 1 4 20 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1089 ordered_query0137 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0180 (by decide +kernel) )) scalar065_10)

theorem coefficient_0211_0211 :
    rowColumnCheck integerGrams directData pair0211 211 = true :=
  row_decoded_column integerGrams directData pair0211 pair0211 211 pair_query0211.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0211 pair0211 23865452385123749400000000000 16 4 (59470379323669476077822786880 +
    (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0211
    pair0211 3 16 3 16 59470379323669476077822786880 47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960 pair_query0211.permutations pair_query0211.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0211 pair0211 211 211 130 2 1 1 14 1 1 59470379323669476077822786880 59470379323669476077822786880 _ _ IntegerQuarticData.holo2 pair_query0211 pair_query0211 holo_map130 holo_dim2
    holo_nums2 entry_holo2_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 16 16 0 0 3 16 67 1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query0204
    ordered_query1088 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0217 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 16 3 16 130 2 1 1 28 1
    1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query0217 ordered_query0217 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0029
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 3 16 3 130 2 10 10 28 1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query1075 ordered_query1075
    mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0290 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 16 3 3 0 0 16 3 67 1 1 47205546730511225992418442960
    47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query1088 ordered_query0204 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1075 (by decide +kernel) ))
    scalar030_07)

theorem coefficient_0211_0461 :
    rowColumnCheck integerGrams directData pair0211 461 = true :=
  row_decoded_column integerGrams directData pair0211 pair0461 461 pair_query0461.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0211 pair0461 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0211 pair0461 3 16 7 20 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0211.permutations
    pair_query0461.permutations (row_hnum_of_cached_queries integerGrams directData pair0211 pair0461 211 461 130 2 1 2 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0211
    pair_query0461 holo_map130 holo_dim2 holo_nums2 entry_holo2_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 7 20 16 4 1 3 14 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0208 ordered_query1356 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    20 7 16 134 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0221 ordered_query0485 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 7 20 3 134 3 7 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1079
    ordered_query1343 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 20 7 3 4 1 4 13 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1092 ordered_query0472 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0173
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0211_0692 :
    rowColumnCheck integerGrams directData pair0211 692 = true :=
  row_decoded_column integerGrams directData pair0211 pair0692 692 pair_query0692.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0211 pair0692 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0211 pair0692 3 16 11 21 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0211.permutations
    pair_query0692.permutations (row_hnum_of_cached_queries integerGrams directData pair0211 pair0692 211 692 130 2 1 3 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0211
    pair_query0692 holo_map130 holo_dim2 holo_nums2 entry_holo2_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 11 21 16 68 1 3 14 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0212 ordered_query1423 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    21 11 16 198 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0222 ordered_query0753 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 11 21 3 198 3 7 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1083
    ordered_query1410 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 21 11 3 68 1 4 13 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1093 ordered_query0740 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0173
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0211_0907 :
    rowColumnCheck integerGrams directData pair0211 907 = true :=
  row_decoded_column integerGrams directData pair0211 pair0907 907 pair_query0907.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0211 pair0907 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0211 pair0907 3 16 15 22 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0211.permutations
    pair_query0907.permutations (row_hnum_of_cached_queries integerGrams directData pair0211 pair0907 211 907 130 2 1 4 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0211
    pair_query0907 holo_map130 holo_dim2 holo_nums2 entry_holo2_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 15 22 16 64 1 3 14 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0216 ordered_query1490 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    22 15 16 194 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0223 ordered_query1021 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 15 22 3 194 3 7 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1087
    ordered_query1477 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 22 15 3 64 1 4 13 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1094 ordered_query1008 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0173
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0211_1298 :
    rowColumnCheck integerGrams directData pair0211 1298 = true :=
  row_decoded_column integerGrams directData pair0211 pair1298 1298 pair_query1298.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0211 pair1298 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0211 pair1298 3 16 23 33 0 0 0 0 0 pair_query0211.permutations pair_query1298.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0211 pair1298 211 1298 130 2 1 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0211 pair_query1298 holo_map130 holo_dim2 holo_nums2 entry_holo2_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 23
    33 16 162 2 1 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0224 ordered_query2227 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 33 23 16 32 1 3 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0234 ordered_query1557 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0140 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 23 33 3 32 1 30 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1095 ordered_query2214
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1213 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 33 23 3 162 2 20 10 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query1105 ordered_query1544 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0570 (by decide +kernel) )) scalar065_10)

theorem coefficient_0211_1340 :
    rowColumnCheck integerGrams directData pair0211 1340 = true :=
  row_decoded_column integerGrams directData pair0211 pair1340 1340 pair_query1340.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0211 pair1340 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0211 pair1340 3 16 24 32 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query0211.permutations
    pair_query1340.permutations (row_hnum_of_cached_queries integerGrams directData pair0211 pair1340 211 1340 130 2 1 13 14 1 (-1) (-48757056057902854962638029692) 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query0211
    pair_query1340 holo_map130 holo_dim2 holo_nums2 entry_holo2_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 24 32 16 170 2 9 25 28 (-1) (-1) (-36054716399599463140659507423)
    (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0225 ordered_query2160 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0277 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 32 24 16 40 2 9 21 28 1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0233 ordered_query1624
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0273 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 24 32 3 40 2 24 18 28 (-1) 1
    36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query1096 ordered_query2147 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0690 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 32 24 3 170 2 20 18 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
    ordered_query1104 ordered_query1611 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0578 (by decide +kernel) )) scalar056_12)

theorem coefficient_0211_1381 :
    rowColumnCheck integerGrams directData pair0211 1381 = true :=
  row_decoded_column integerGrams directData pair0211 pair1381 1381 pair_query1381.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0211 pair1381 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0211
    pair1381 3 16 25 31 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query0211.permutations pair_query1381.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0211 pair1381 211 1381 130 2 1 12 14 1 (-1) 48757056057902854962638029692 (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query0211 pair_query1381 holo_map130
    holo_dim2 holo_nums2 entry_holo2_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 25 31 16 42 2 9 25 28 1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query0226 ordered_query2093 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0277 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 31 25 16 168 2 9 21 28
    (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0232 ordered_query1691 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0273 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 25 31 3 168 2 24 18 28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query1097
    ordered_query2080 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0690 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 31 25 3 42 2 20 18 28
    (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query1103 ordered_query1678 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0578
    (by decide +kernel) )) scalar056_00)

theorem coefficient_0211_1421 :
    rowColumnCheck integerGrams directData pair0211 1421 = true :=
  row_decoded_column integerGrams directData pair0211 pair1421 1421 pair_query1421.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0211 pair1421 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0211 pair1421 3 16 26 30 0 0 0 0 0 pair_query0211.permutations pair_query1421.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0211 pair1421 211 1421 130 2 1 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0211 pair_query1421 holo_map130 holo_dim2 holo_nums2 entry_holo2_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 26
    30 16 34 1 3 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0227 ordered_query2026 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0150 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 30 26 16 160 2 1 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0231 ordered_query1758 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 26 30 3 160 2 24 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1098 ordered_query2013
    First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0682 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 30 26 3 34 1 20 13 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query1102 ordered_query1745 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0813 (by decide +kernel) )) scalar065_10)

theorem coefficient_0211_1904 :
    rowColumnCheck integerGrams directData pair0211 1904 = true :=
  row_decoded_column integerGrams directData pair0211 pair1904 1904 pair_query1904.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0211 pair1904 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0211 pair1904 3 16 40 44 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0211.permutations
    pair_query1904.permutations (row_hnum_of_cached_queries integerGrams directData pair0211 pair1904 211 1904 130 2 1 5 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0211
    pair_query1904 holo_map130 holo_dim2 holo_nums2 entry_holo2_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 40 44 16 1 1 3 17 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0241 ordered_query2964 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0137 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 44 40 16 131 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0245 ordered_query2696 mixed_map131 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 40 44 3 131 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query1112 ordered_query2951 mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16
    44 40 3 1 1 7 13 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1116 ordered_query2683 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0293 (by decide +kernel) )) scalar063_03)

theorem coefficient_0211_2129 :
    rowColumnCheck integerGrams directData pair0211 2129 = true :=
  row_decoded_column integerGrams directData pair0211 pair2129 2129 pair_query2129.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0211 pair2129 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0211 pair2129 3 16 50 54 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0211.permutations
    pair_query2129.permutations (row_hnum_of_cached_queries integerGrams directData pair0211 pair2129 211 2129 130 2 1 6 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0211
    pair_query2129 holo_map130 holo_dim2 holo_nums2 entry_holo2_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 50 54 16 17 1 3 17 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0251 ordered_query3634 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0137 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 54 50 16 147 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0255 ordered_query3366 mixed_map147 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 50 54 3 147 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query1122 ordered_query3621 mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16
    54 50 3 17 1 7 13 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1126 ordered_query3353 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0293 (by decide +kernel) )) scalar063_03)

theorem coefficient_0211_2254 :
    rowColumnCheck integerGrams directData pair0211 2254 = true :=
  row_decoded_column integerGrams directData pair0211 pair2254 2254 pair_query2254.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0211 pair2254 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0211 pair2254 3 16 60 64 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0211.permutations
    pair_query2254.permutations (row_hnum_of_cached_queries integerGrams directData pair0211 pair2254 211 2254 130 2 1 7 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0211
    pair_query2254 holo_map130 holo_dim2 holo_nums2 entry_holo2_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 60 64 16 16 1 3 17 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0261 ordered_query4304 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0137 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 64 60 16 146 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0265 ordered_query4036 First066Data.first066_mixed_map146
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 60 64 3 146 3 1 11 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1132 ordered_query4291 First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 16 64 60 3 16 1 7 13 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1136 ordered_query4023 First066Data.first066_mixed_map016
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0293 (by decide +kernel) )) scalar063_03)

theorem coefficient_0212_0018 :
    rowColumnCheck integerGrams directData pair0212 18 = true :=
  row_decoded_column integerGrams directData pair0212 pair0018 18 pair_query0018.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0212 pair0018 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0212 pair0018 3 17 0 18 0 0 0 0 0 pair_query0212.permutations pair_query0018.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0212 pair0018 212 18 138 2 9 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0212 pair_query0018 holo_map138 holo_dim2 holo_nums2 entry_holo2_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 0
    18 17 128 1 10 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0201 ordered_query1223 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0424 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 18 0 17 10 2 9 0 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0219 ordered_query0017 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0252 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 0 18 3 10 2 17 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1139 ordered_query1209 mixed_map010 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0494 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 18 0 3 128 1 34 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1157 ordered_query0003 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1360 (by decide +kernel) )) scalar065_10)

theorem coefficient_0212_0085 :
    rowColumnCheck integerGrams directData pair0212 85 = true :=
  row_decoded_column integerGrams directData pair0212 pair0085 85 pair_query0085.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0212 pair0085 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0212 pair0085 3 17 1 19 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0212.permutations
    pair_query0085.permutations (row_hnum_of_cached_queries integerGrams directData pair0212 pair0085 212 85 138 2 9 8 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query0212 pair_query0085 holo_map138 holo_dim2 holo_nums2 entry_holo2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 1 19 17 136 1 30 34 40 (-1) (-1) (-12648297200492626168200029325)
    (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0202 ordered_query1290 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1234 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 19 1 17 2 1 3 1 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0220 ordered_query0084 First066Data.first066_mixed_map002
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 1 19 3 2 1 11 13 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query1140 ordered_query1276 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0453 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 19 1 3 136 1 24 20 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query1158 ordered_query0070 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0980 (by decide +kernel) )) scalar030_02)

theorem coefficient_0212_0147 :
    rowColumnCheck integerGrams directData pair0212 147 = true :=
  row_decoded_column integerGrams directData pair0212 pair0147 147 pair_query0147.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0212 pair0147 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0212 pair0147 3 17 2 16 0 0 0 0 0 pair_query0212.permutations pair_query0147.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0212 pair0147 212 147 138 2 9 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0212 pair_query0147 holo_map138 holo_dim2 holo_nums2 entry_holo2_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 2
    16 17 8 1 30 4 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0203 ordered_query1089 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1204 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 16 2 17 130 2 1 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0217 ordered_query0151 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0036
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 2 16 3 130 2 19 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1141 ordered_query1075 mixed_map130 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0542 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 16 2 3 8 1 14 20 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1155 ordered_query0137 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0580 (by decide +kernel) )) scalar065_10)

theorem coefficient_0212_0212 :
    rowColumnCheck integerGrams directData pair0212 212 = true :=
  row_decoded_column integerGrams directData pair0212 pair0212 212 pair_query0212.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0212 pair0212 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0212 pair0212 3 17 3 17 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0212.permutations
    pair_query0212.permutations (row_hnum_of_cached_queries integerGrams directData pair0212 pair0212 212 212 138 2 9 9 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0212
    pair_query0212 holo_map138 holo_dim2 holo_nums2 entry_holo2_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 17 17 0 0 3 17 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0204 ordered_query1156 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0218 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 17 3 17 138 2 9 9 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0218 ordered_query0218 mixed_map138 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0261 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 3 17 3 138 2 18 18 28 (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query1142 ordered_query1142 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0522 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    17 3 3 0 0 17 3 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query1156 ordered_query0204 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1142 (by decide +kernel) )) scalar047_03)

theorem coefficient_0212_0401 :
    rowColumnCheck integerGrams directData pair0212 401 = true :=
  row_decoded_column integerGrams directData pair0212 pair0401 401 pair_query0401.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0212 pair0401 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0212 pair0401 3 17 6 20 0 0 0 0 0 pair_query0212.permutations pair_query0401.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0212 pair0401 212 401 138 2 9 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0212 pair_query0401 holo_map138 holo_dim2 holo_nums2 entry_holo2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 6
    20 17 12 2 9 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0207 ordered_query1357 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0263 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 20 6 17 134 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0221 ordered_query0419 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0003
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 6 20 3 134 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1145 ordered_query1343 mixed_map134 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 20 6 3 12 2 2 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1159 ordered_query0405 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0074 (by decide +kernel) )) scalar065_10)

theorem coefficient_0212_0636 :
    rowColumnCheck integerGrams directData pair0212 636 = true :=
  row_decoded_column integerGrams directData pair0212 pair0636 636 pair_query0636.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0212 pair0636 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0212 pair0636 3 17 10 21 0 0 0 0 0 pair_query0212.permutations pair_query0636.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0212 pair0636 212 636 138 2 9 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0212 pair_query0636 holo_map138 holo_dim2 holo_nums2 entry_holo2_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    10 21 17 76 2 9 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0211 ordered_query1424 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0263 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 21 10 17 198 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0222 ordered_query0687 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 10 21 3 198 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1149 ordered_query1410 mixed_map198 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 21 10 3 76 2 2 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1160 ordered_query0673 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0074 (by decide +kernel) )) scalar065_10)

theorem coefficient_0212_0855 :
    rowColumnCheck integerGrams directData pair0212 855 = true :=
  row_decoded_column integerGrams directData pair0212 pair0855 855 pair_query0855.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0212 pair0855 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0212 pair0855 3 17 14 22 0 0 0 0 0 pair_query0212.permutations pair_query0855.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0212 pair0855 212 855 138 2 9 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0212 pair_query0855 holo_map138 holo_dim2 holo_nums2 entry_holo2_0130 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    14 22 17 72 2 9 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0215 ordered_query1491 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0263 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 22 14 17 194 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0223 ordered_query0955 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 14 22 3 194 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1153 ordered_query1477 mixed_map194 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 22 14 3 72 2 2 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1161 ordered_query0941 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0074 (by decide +kernel) )) scalar065_10)

theorem coefficient_0212_1297 :
    rowColumnCheck integerGrams directData pair0212 1297 = true :=
  row_decoded_column integerGrams directData pair0212 pair1297 1297 pair_query1297.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0212 pair1297 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0212
    pair1297 3 17 23 32 (-181455657647865285794310501300) 8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730 pair_query0212.permutations pair_query1297.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0212 pair1297 212 1297 138 2 9 10 14 (-1) 1 181455657647865285794310501300 (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0212 pair_query1297 holo_map138
    holo_dim2 holo_nums2 entry_holo2_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 23 32 17 162 2 1 26 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
    ordered_query0224 ordered_query2161 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 32 23 17 40 2 9 20 28 1
    (-1) (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query0233 ordered_query1558 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 23 32 3 40 2 25 18 28 (-1) 1 (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query1162
    ordered_query2147 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0718 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 32 23 3 162 2 23 10
    28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query1171 ordered_query1544 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0654
    (by decide +kernel) )) scalar047_01)

theorem coefficient_0212_1341 :
    rowColumnCheck integerGrams directData pair0212 1341 = true :=
  row_decoded_column integerGrams directData pair0212 pair1341 1341 pair_query1341.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0212 pair1341 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0212 pair1341 3 17 24 33 0 0 0 0 0 pair_query0212.permutations pair_query1341.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0212 pair1341 212 1341 138 2 9 12 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0212 pair_query1341 holo_map138 holo_dim2 holo_nums2 entry_holo2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams
    directData 3 24 33 17 170 2 9 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0225 ordered_query2228 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0279 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 33 24 17 32 1 3 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0234 ordered_query1625 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0141 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 24 33 3 32 1 31 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1163 ordered_query2214
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1253 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 33 24 3 170 2 22 18 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query1172 ordered_query1611 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0634 (by decide +kernel) )) scalar065_10)

theorem coefficient_0212_1380 :
    rowColumnCheck integerGrams directData pair0212 1380 = true :=
  row_decoded_column integerGrams directData pair0212 pair1380 1380 pair_query1380.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0212 pair1380 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0212 pair1380 3 17 25 30 181455657647865285794310501300 (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675) pair_query0212.permutations
    pair_query1380.permutations (row_hnum_of_cached_queries integerGrams directData pair0212 pair1380 212 1380 138 2 9 11 14 (-1) 1 (-181455657647865285794310501300) 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0212
    pair_query1380 holo_map138 holo_dim2 holo_nums2 entry_holo2_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 25 30 17 42 2 9 24 28 1 (-1) 34243527198477718498674462165 (-34243527198477718498674462165)
    IntegerQuarticData.mixed2 ordered_query0226 ordered_query2027 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0276 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    30 25 17 160 2 1 22 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0231 ordered_query1692 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 25 30 3 160 2 27 10 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query1164 ordered_query2013 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0766 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 17 30 25 3 42 2 21 18 28 (-1) 1 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2 ordered_query1169 ordered_query1678 mixed_map042 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0606 (by decide +kernel) )) scalar030_00)

theorem coefficient_0212_1422 :
    rowColumnCheck integerGrams directData pair0212 1422 = true :=
  row_decoded_column integerGrams directData pair0212 pair1422 1422 pair_query1422.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0212 pair1422 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0212 pair1422 3 17 26 31 0 0 0 0 0 pair_query0212.permutations pair_query1422.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0212 pair1422 212 1422 138 2 9 13 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0212 pair_query1422 holo_map138 holo_dim2 holo_nums2 entry_holo2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams
    directData 3 26 31 17 34 1 3 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0227 ordered_query2094 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0151
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 31 26 17 168 2 9 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0232 ordered_query1759 First066Data.first066_mixed_map168
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0275 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 26 31 3 168 2 26 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2
    ordered_query1165 ordered_query2080 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0746 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 31
    26 3 34 1 21 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1170 ordered_query1745 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0853 (by decide +kernel) ))
    scalar065_10)

theorem coefficient_0212_1877 :
    rowColumnCheck integerGrams directData pair0212 1877 = true :=
  row_decoded_column integerGrams directData pair0212 pair1877 1877 pair_query1877.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0212 pair1877 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0212 pair1877 3 17 39 44 0 0 0 0 0 pair_query0212.permutations pair_query1877.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0212 pair1877 212 1877 138 2 9 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0212 pair_query1877 holo_map138 holo_dim2 holo_nums2 entry_holo2_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    39 44 17 9 2 9 14 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0240 ordered_query2965 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0266 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 44 39 17 131 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0245 ordered_query2630 mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 39 44 3 131 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1178 ordered_query2951 mixed_map131 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 44 39 3 9 2 5 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1183 ordered_query2616 mixed_map009
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0158 (by decide +kernel) )) scalar065_10)

theorem coefficient_0212_2112 :
    rowColumnCheck integerGrams directData pair0212 2112 = true :=
  row_decoded_column integerGrams directData pair0212 pair2112 2112 pair_query2112.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0212 pair2112 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0212 pair2112 3 17 49 54 0 0 0 0 0 pair_query0212.permutations pair_query2112.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0212 pair2112 212 2112 138 2 9 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0212 pair_query2112 holo_map138 holo_dim2 holo_nums2 entry_holo2_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    49 54 17 25 2 9 14 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0250 ordered_query3635 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0266 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 54 49 17 147 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0255 ordered_query3300 mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 49 54 3 147 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1188 ordered_query3621 mixed_map147 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 54 49 3 25 2 5 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1193 ordered_query3286 mixed_map025
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0158 (by decide +kernel) )) scalar065_10)

theorem coefficient_0212_2247 :
    rowColumnCheck integerGrams directData pair0212 2247 = true :=
  row_decoded_column integerGrams directData pair0212 pair2247 2247 pair_query2247.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0212 pair2247 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0212 pair2247 3 17 59 64 0 0 0 0 0 pair_query0212.permutations pair_query2247.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0212 pair2247 212 2247 138 2 9 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0212 pair_query2247 holo_map138 holo_dim2 holo_nums2 entry_holo2_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    59 64 17 24 2 9 14 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0260 ordered_query4305 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0266 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 64 59 17 146 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0265 ordered_query3970 First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 59 64 3 146 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1198 ordered_query4291
    First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 64 59 3 24 2 5 18 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query1203 ordered_query3956 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0158 (by decide +kernel) )) scalar065_10)

theorem coefficient_0213_0017 :
    rowColumnCheck integerGrams directData pair0213 17 = true :=
  row_decoded_column integerGrams directData pair0213 pair0017 17 pair_query0017.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0213 pair0017 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0213 pair0017 3 18 0 17 0 0 0 0 0 pair_query0213.permutations pair_query0017.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0213 pair0017 213 17 10 2 9 0 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0213 pair_query0017 holo_map010 holo_dim2 holo_nums2 entry_holo2_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 0 17
    18 128 1 10 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0201 ordered_query1157 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0434 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 17 0 18 138 2 9 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0218 ordered_query0018 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0252 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 0 17 3 138 2 17 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1206 ordered_query1142 mixed_map138 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0494 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 17 0 3 128 1 24 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1223 ordered_query0003 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0960 (by decide +kernel) )) scalar065_10)

theorem coefficient_0213_0082 :
    rowColumnCheck integerGrams directData pair0213 82 = true :=
  row_decoded_column integerGrams directData pair0213 pair0082 82 pair_query0082.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0213 pair0082 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0213 pair0082 3 18 1 16 0 0 0 0 0 pair_query0213.permutations pair_query0082.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0213 pair0082 213 82 10 2 9 1 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0213 pair_query0082 holo_map010 holo_dim2 holo_nums2 entry_holo2_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 1 16
    18 136 1 30 4 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0202 ordered_query1090 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1204 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 16 1 18 130 2 1 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0217 ordered_query0085 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 1 16 3 130 2 18 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1207 ordered_query1075 mixed_map130 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0514 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 16 1 3 136 1 14 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1222 ordered_query0070 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0580 (by decide +kernel) )) scalar065_10)

theorem coefficient_0213_0150 :
    rowColumnCheck integerGrams directData pair0213 150 = true :=
  row_decoded_column integerGrams directData pair0213 pair0150 150 pair_query0150.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0213 pair0150 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0213 pair0150 3 18 2 19 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0213.permutations
    pair_query0150.permutations (row_hnum_of_cached_queries integerGrams directData pair0213 pair0150 213 150 10 2 9 8 14 1 1 (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2 pair_query0213
    pair_query0150 holo_map010 holo_dim2 holo_nums2 entry_holo2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 2 19 18 8 1 30 34 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325)
    IntegerQuarticData.mixed1 ordered_query0203 ordered_query1291 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1234 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    19 2 18 2 1 3 2 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0220 ordered_query0152 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 2 19 3 2 1 12 13 40 1 1 56544334180757666293273558335 56544334180757666293273558335
    IntegerQuarticData.mixed1 ordered_query1208 ordered_query1276 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0493 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 18 19 2 3 8 1 24 20 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query1225 ordered_query0137 mixed_map008 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0980 (by decide +kernel) )) scalar030_02)

theorem coefficient_0213_0213 :
    rowColumnCheck integerGrams directData pair0213 213 = true :=
  row_decoded_column integerGrams directData pair0213 pair0213 213 pair_query0213.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0213 pair0213 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0213 pair0213 3 18 3 18 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0213.permutations
    pair_query0213.permutations (row_hnum_of_cached_queries integerGrams directData pair0213 pair0213 213 213 10 2 9 9 14 1 1 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0213
    pair_query0213 holo_map010 holo_dim2 holo_nums2 entry_holo2_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 18 18 0 0 3 18 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0204 ordered_query1224 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0219 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 18 3 18 10 2 9 9 28 1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0219 ordered_query0219 mixed_map010 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0261 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 3 18 3 10 2 18 18 28 1 1 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query1209 ordered_query1209 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0522 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    18 3 3 0 0 18 3 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query1224 ordered_query0204 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1209 (by decide +kernel) )) scalar047_03)

theorem coefficient_0213_0340 :
    rowColumnCheck integerGrams directData pair0213 340 = true :=
  row_decoded_column integerGrams directData pair0213 pair0340 340 pair_query0340.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0213 pair0340 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0213 pair0340 3 18 5 20 0 0 0 0 0 pair_query0213.permutations pair_query0340.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0213 pair0340 213 340 10 2 9 2 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0213 pair_query0340 holo_map010 holo_dim2 holo_nums2 entry_holo2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 5 20
    18 140 2 9 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0206 ordered_query1358 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0263 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 20 5 18 134 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0221 ordered_query0353 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 5 20 3 134 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1211 ordered_query1343 mixed_map134 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 20 5 3 140 2 2 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1226 ordered_query0338 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0074 (by decide +kernel) )) scalar065_10)

theorem coefficient_0213_0579 :
    rowColumnCheck integerGrams directData pair0213 579 = true :=
  row_decoded_column integerGrams directData pair0213 pair0579 579 pair_query0579.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0213 pair0579 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0213 pair0579 3 18 9 21 0 0 0 0 0 pair_query0213.permutations pair_query0579.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0213 pair0579 213 579 10 2 9 3 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0213 pair_query0579 holo_map010 holo_dim2 holo_nums2 entry_holo2_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 9 21
    18 204 2 9 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0210 ordered_query1425 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0263 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 21 9 18 198 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0222 ordered_query0621 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 9 21 3 198 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1215 ordered_query1410 mixed_map198 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 21 9 3 204 2 2 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1227 ordered_query0606 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0074 (by decide +kernel) )) scalar065_10)

theorem coefficient_0213_0802 :
    rowColumnCheck integerGrams directData pair0213 802 = true :=
  row_decoded_column integerGrams directData pair0213 pair0802 802 pair_query0802.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0213 pair0802 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0213 pair0802 3 18 13 22 0 0 0 0 0 pair_query0213.permutations pair_query0802.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0213 pair0802 213 802 10 2 9 4 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0213 pair_query0802 holo_map010 holo_dim2 holo_nums2 entry_holo2_0130 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 13 22
    18 200 2 9 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0214 ordered_query1492 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0263 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 22 13 18 194 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0223 ordered_query0889 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 13 22 3 194 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1219 ordered_query1477 mixed_map194 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 22 13 3 200 2 2 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1228 ordered_query0874 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0074 (by decide +kernel) )) scalar065_10)

theorem coefficient_0213_1296 :
    rowColumnCheck integerGrams directData pair0213 1296 = true :=
  row_decoded_column integerGrams directData pair0213 pair1296 1296 pair_query1296.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0213 pair1296 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0213 pair1296 3 18 23 31 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query0213.permutations
    pair_query1296.permutations (row_hnum_of_cached_queries integerGrams directData pair0213 pair1296 213 1296 10 2 9 10 14 1 1 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0213
    pair_query1296 holo_map010 holo_dim2 holo_nums2 entry_holo2_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 23 31 18 162 2 1 27 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query0224 ordered_query2095 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    31 23 18 168 2 9 20 28 (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0232 ordered_query1559 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 23 31 3 168 2 25 18 28 (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query1229 ordered_query2080 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0718 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 18 31 23 3 162 2 22 10 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query1237 ordered_query1544 mixed_map162 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0626 (by decide +kernel) )) scalar047_00)

theorem coefficient_0213_1338 :
    rowColumnCheck integerGrams directData pair0213 1338 = true :=
  row_decoded_column integerGrams directData pair0213 pair1338 1338 pair_query1338.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0213 pair1338 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0213
    pair1338 3 18 24 30 (-181455657647865285794310501300) 34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675 pair_query0213.permutations pair_query1338.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0213 pair1338 213 1338 10 2 9 11 14 1 1 (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0213 pair_query1338 holo_map010
    holo_dim2 holo_nums2 entry_holo2_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 24 30 18 170 2 9 24 28 (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
    ordered_query0225 ordered_query2028 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0276 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 30 24 18 160 2 1 23 28 1 1
    8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0231 ordered_query1626 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 24 30 3 160 2 26 10 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query1230
    ordered_query2013 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0738 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 30 24 3 170 2 21 18
    28 (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query1236 ordered_query1611 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0606
    (by decide +kernel) )) scalar030_01)

theorem coefficient_0213_1383 :
    rowColumnCheck integerGrams directData pair0213 1383 = true :=
  row_decoded_column integerGrams directData pair0213 pair1383 1383 pair_query1383.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0213 pair1383 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0213 pair1383 3 18 25 33 0 0 0 0 0 pair_query0213.permutations pair_query1383.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0213 pair1383 213 1383 10 2 9 12 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0213 pair_query1383 holo_map010 holo_dim2 holo_nums2 entry_holo2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 25
    33 18 42 2 9 27 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0226 ordered_query2229 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0279 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 33 25 18 32 1 3 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0234 ordered_query1693 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0142 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 25 33 3 32 1 32 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1231 ordered_query2214
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1293 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 33 25 3 42 2 22 18 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query1239 ordered_query1678 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0634 (by decide +kernel) )) scalar065_10)

theorem coefficient_0213_1423 :
    rowColumnCheck integerGrams directData pair0213 1423 = true :=
  row_decoded_column integerGrams directData pair0213 pair1423 1423 pair_query1423.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0213 pair1423 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0213 pair1423 3 18 26 32 0 0 0 0 0 pair_query0213.permutations pair_query1423.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0213 pair1423 213 1423 10 2 9 13 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0213 pair_query1423 holo_map010 holo_dim2 holo_nums2 entry_holo2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 26
    32 18 34 1 3 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0227 ordered_query2162 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0152 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 32 26 18 40 2 9 23 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0233 ordered_query1760 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0275 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 26 32 3 40 2 26 18 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1232 ordered_query2147
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0746 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 32 26 3 34 1 22 13 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query1238 ordered_query1745 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0893 (by decide +kernel) )) scalar065_10)

theorem coefficient_0213_1849 :
    rowColumnCheck integerGrams directData pair0213 1849 = true :=
  row_decoded_column integerGrams directData pair0213 pair1849 1849 pair_query1849.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0213 pair1849 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0213 pair1849 3 18 38 44 0 0 0 0 0 pair_query0213.permutations pair_query1849.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0213 pair1849 213 1849 10 2 9 5 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0213 pair_query1849 holo_map010 holo_dim2 holo_nums2 entry_holo2_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 38
    44 18 137 2 9 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0239 ordered_query2966 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0266 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 44 38 18 131 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0245 ordered_query2564 mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 38 44 3 131 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1244 ordered_query2951 mixed_map131 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 44 38 3 137 2 5 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1250 ordered_query2549 mixed_map137
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0158 (by decide +kernel) )) scalar065_10)

theorem coefficient_0213_2094 :
    rowColumnCheck integerGrams directData pair0213 2094 = true :=
  row_decoded_column integerGrams directData pair0213 pair2094 2094 pair_query2094.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0213 pair2094 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0213 pair2094 3 18 48 54 0 0 0 0 0 pair_query0213.permutations pair_query2094.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0213 pair2094 213 2094 10 2 9 6 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0213 pair_query2094 holo_map010 holo_dim2 holo_nums2 entry_holo2_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 48
    54 18 153 2 9 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0249 ordered_query3636 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0266 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 54 48 18 147 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0255 ordered_query3234 mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 48 54 3 147 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1254 ordered_query3621 mixed_map147 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 54 48 3 153 2 5 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1260 ordered_query3219 mixed_map153
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0158 (by decide +kernel) )) scalar065_10)

theorem coefficient_0213_2239 :
    rowColumnCheck integerGrams directData pair0213 2239 = true :=
  row_decoded_column integerGrams directData pair0213 pair2239 2239 pair_query2239.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0213 pair2239 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0213 pair2239 3 18 58 64 0 0 0 0 0 pair_query0213.permutations pair_query2239.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0213 pair2239 213 2239 10 2 9 7 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0213 pair_query2239 holo_map010 holo_dim2 holo_nums2 entry_holo2_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 58
    64 18 152 2 9 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0259 ordered_query4306 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0266 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 64 58 18 146 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0265 ordered_query3904 First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 58 64 3 146 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1264 ordered_query4291
    First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 64 58 3 152 2 5 18 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query1270 ordered_query3889 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0158 (by decide +kernel) )) scalar065_10)

theorem coefficient_0214_0016 :
    rowColumnCheck integerGrams directData pair0214 16 = true :=
  row_decoded_column integerGrams directData pair0214 pair0016 16 pair_query0016.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0214 pair0016 23865452385123749400000000000 0 4 ((-4375064988034342296894599400) +
    ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0214 pair0016 3 19 0 16 (-4375064988034342296894599400) (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670) pair_query0214.permutations
    pair_query0016.permutations (row_hnum_of_cached_queries integerGrams directData pair0214 pair0016 214 16 2 1 3 0 20 1 1 (-4375064988034342296894599400) (-4375064988034342296894599400) _ _ IntegerQuarticData.holo1 pair_query0214
    pair_query0016 holo_map002 holo_dim1 holo_nums1 entry_holo1_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 0 16 19 128 1 10 4 40 1 1 (-35964312992178502628690843850) (-35964312992178502628690843850)
    IntegerQuarticData.mixed1 ordered_query0201 ordered_query1091 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0404 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    16 0 19 130 2 1 0 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query0217 ordered_query0019 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 0 16 3 130 2 17 10 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query1273
    ordered_query1075 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0486 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 16 0 3 128 1 14 0 40 1 1
    (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1 ordered_query1289 ordered_query0003 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0560
    (by decide +kernel) )) scalar057_05)

theorem coefficient_0214_0083 :
    rowColumnCheck integerGrams directData pair0214 83 = true :=
  row_decoded_column integerGrams directData pair0214 pair0083 83 pair_query0083.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0214 pair0083 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0214 pair0083 3 19 1 17 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0214.permutations
    pair_query0083.permutations (row_hnum_of_cached_queries integerGrams directData pair0214 pair0083 214 83 2 1 3 1 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0214
    pair_query0083 holo_map002 holo_dim1 holo_nums1 entry_holo1_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 1 17 19 136 1 30 24 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0202 ordered_query1158 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1224 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 17 1 19 138 2 9 8 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0218 ordered_query0086 mixed_map138
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0260 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 1 17 3 138 2 19 18 28 (-1) (-1) (-42773871995809451815868459910)
    (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query1274 ordered_query1142 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0550 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 19 17 1 3 136 1 34 20 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query1290 ordered_query0070 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1380 (by decide +kernel) )) scalar057_01)

theorem coefficient_0214_0149 :
    rowColumnCheck integerGrams directData pair0214 149 = true :=
  row_decoded_column integerGrams directData pair0214 pair0149 149 pair_query0149.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0214 pair0149 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0214 pair0149 3 19 2 18 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0214.permutations
    pair_query0149.permutations (row_hnum_of_cached_queries integerGrams directData pair0214 pair0149 214 149 2 1 3 2 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0214
    pair_query0149 holo_map002 holo_dim1 holo_nums1 entry_holo1_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 2 18 19 8 1 30 24 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130)
    IntegerQuarticData.mixed1 ordered_query0203 ordered_query1225 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    18 2 19 10 2 9 8 28 1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0219 ordered_query0153 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0260 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 2 18 3 10 2 19 18 28 1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query1275
    ordered_query1209 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0550 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 18 2 3 8 1 34 20 40 1 1
    (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query1291 ordered_query0137 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1380
    (by decide +kernel) )) scalar057_01)

theorem coefficient_0214_0214 :
    rowColumnCheck integerGrams directData pair0214 214 = true :=
  row_decoded_column integerGrams directData pair0214 pair0214 214 pair_query0214.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0214 pair0214 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0214 pair0214 3 19 3 19 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query0214.permutations
    pair_query0214.permutations (row_hnum_of_cached_queries integerGrams directData pair0214 pair0214 214 214 2 1 3 3 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query0214
    pair_query0214 holo_map002 holo_dim1 holo_nums1 entry_holo1_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 19 19 0 0 3 19 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query0204 ordered_query1292 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0220 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 19 3 19 2 1 3 3 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query0220 ordered_query0220 First066Data.first066_mixed_map002
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 3 19 3 2 1 13 13 40 1 1 61196694236783576917137692000
    61196694236783576917137692000 IntegerQuarticData.mixed1 ordered_query1276 ordered_query1276 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0533 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 19 19 3 3 0 0 19 3 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query1292 ordered_query0204
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1276 (by decide +kernel) )) scalar057_06)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
