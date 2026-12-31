/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First013/Proofs/ColumnBatches/Batch007
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First013/Proofs/ColumnBatches/Batch007.coefficient_0837_1858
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Entries013Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Entries013Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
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

theorem coefficient_0837_1858 :
    rowColumnCheck integerGrams directData pair0837 1858 = true :=
  row_decoded_column integerGrams directData pair0837 pair1858 1858 pair_query1858.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0837 pair1858 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0837 pair1858 13 57 38 53 0 0 0 0 0 pair_query0837.permutations pair_query1858.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0837 pair1858 837 1858 88 3 2 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0837 pair_query1858 holo_map088 holo_dim3 holo_nums3 entry_holo3_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    38 53 57 65 2 2 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0909 ordered_query3608 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0077 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 53 38 57 25 2 4 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0924 ordered_query2603 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 38 53 13 25 2 24 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3857 ordered_query3564 mixed_map025 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0685 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 53 38 13 65 2 24 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3872 ordered_query2559 mixed_map065
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0683 (by decide +kernel) )) scalar065_10)

theorem coefficient_0837_1983 :
    rowColumnCheck integerGrams directData pair0837 1983 = true :=
  row_decoded_column integerGrams directData pair0837 pair1983 1983 pair_query1983.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0837 pair1983 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0837 pair1983 13 57 43 48 0 0 0 0 0 pair_query0837.permutations pair_query1983.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0837 pair1983 837 1983 88 3 2 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0837 pair_query1983 holo_map088 holo_dim3 holo_nums3 entry_holo3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    43 48 57 9 2 4 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0914 ordered_query3273 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0133 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 48 43 57 81 2 2 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0919 ordered_query2938 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 43 48 13 81 2 24 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3862 ordered_query3229 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0683 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 48 43 13 9 2 24 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3867 ordered_query2894 mixed_map009
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0685 (by decide +kernel) )) scalar065_10)

theorem coefficient_0838_0063 :
    rowColumnCheck integerGrams directData pair0838 63 = true :=
  row_decoded_column integerGrams directData pair0838 pair0063 63 pair_query0063.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0838 pair0063 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0838 pair0063 13 58 0 63 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0838.permutations
    pair_query0063.permutations (row_hnum_of_cached_queries integerGrams directData pair0838 pair0063 838 63 80 2 2 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0838
    pair_query0063 holo_map080 holo_dim2 holo_nums2 entry_holo2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 0 63 58 72 2 17 16 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0871 ordered_query4279 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0492 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    63 0 58 24 2 4 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0934 ordered_query0058 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 0 63 13 24 2 17 13 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query3886 ordered_query4234 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0489 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 58 63 0 13 72 2 7 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3949 ordered_query0013 mixed_map072 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0196 (by decide +kernel) )) scalar063_04)

theorem coefficient_0838_0320 :
    rowColumnCheck integerGrams directData pair0838 320 = true :=
  row_decoded_column integerGrams directData pair0838 pair0320 320 pair_query0320.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0838 pair0320 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0838 pair0320 13 58 4 62 0 0 0 0 0 pair_query0838.permutations pair_query0320.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0838 pair0320 838 320 80 2 2 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0838 pair_query0320 holo_map080 holo_dim2 holo_nums2 entry_holo2_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 4
    62 58 76 2 25 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0875 ordered_query4212 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0716 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 62 4 58 28 3 6 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0933 ordered_query0326 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 4 62 13 28 3 8 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3890 ordered_query4167 mixed_map028 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 62 4 13 76 2 7 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3948 ordered_query0281 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0216 (by decide +kernel) )) scalar065_10)

theorem coefficient_0838_0561 :
    rowColumnCheck integerGrams directData pair0838 561 = true :=
  row_decoded_column integerGrams directData pair0838 pair0561 561 pair_query0561.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0838 pair0561 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0838 pair0561 13 58 8 61 0 0 0 0 0 pair_query0838.permutations pair_query0561.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0838 pair0561 838 561 80 2 2 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0838 pair_query0561 holo_map080 holo_dim2 holo_nums2 entry_holo2_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 8
    61 58 12 2 25 16 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0879 ordered_query4145 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0716 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 61 8 58 92 3 6 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0932 ordered_query0594 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 8 61 13 92 3 8 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3894 ordered_query4100 mixed_map092 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 61 8 13 12 2 7 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3947 ordered_query0549 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0216 (by decide +kernel) )) scalar065_10)

theorem coefficient_0838_0783 :
    rowColumnCheck integerGrams directData pair0838 783 = true :=
  row_decoded_column integerGrams directData pair0838 pair0783 783 pair_query0783.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0838 pair0783 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0838 pair0783 13 58 12 57 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0838.permutations
    pair_query0783.permutations (row_hnum_of_cached_queries integerGrams directData pair0838 pair0783 838 783 80 2 2 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0838
    pair_query0783 holo_map080 holo_dim2 holo_nums2 entry_holo2_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 12 57 58 8 1 13 9 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0883 ordered_query3877 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0529 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    57 12 58 88 3 2 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0928 ordered_query0862 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 12 57 13 88 3 8 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3898
    ordered_query3832 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 57 12 13 8 1 19 3 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3943 ordered_query0817 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0763
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0838_0838 :
    rowColumnCheck integerGrams directData pair0838 838 = true :=
  row_decoded_column integerGrams directData pair0838 pair0838 838 pair_query0838.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0838 pair0838 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0838
    pair0838 13 58 13 58 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0838.permutations pair_query0838.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0838 pair0838 838 838 80 2 2 2 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0838 pair_query0838 holo_map080 holo_dim2
    holo_nums2 entry_holo2_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 13 58 58 0 0 13 58 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query0884
    ordered_query3944 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0929 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 58 13 58 80 2 2 2 28
    1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0929 ordered_query0929 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 13 58 13 80 2 11 11 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3899
    ordered_query3899 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0319 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 58 13 13 0 0 58 13 67
    1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query3944 ordered_query0884 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3899 (by decide +kernel) )) scalar063_06)

theorem coefficient_0838_0892 :
    rowColumnCheck integerGrams directData pair0838 892 = true :=
  row_decoded_column integerGrams directData pair0838 pair0892 892 pair_query0892.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0838 pair0892 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0838 pair0892 13 58 14 59 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0838.permutations
    pair_query0892.permutations (row_hnum_of_cached_queries integerGrams directData pair0838 pair0892 838 892 80 2 2 3 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0838
    pair_query0892 holo_map080 holo_dim2 holo_nums2 entry_holo2_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 14 59 58 128 1 33 29 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0885 ordered_query4011 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1349 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 59 14 58 208 3 4 3 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0930 ordered_query0996 mixed_map208
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 14 59 13 208 3 10 9 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3900 ordered_query3966 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0189 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 58 59 14 13 128 1 39 23 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3945 ordered_query0951 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1583 (by decide +kernel) )) scalar063_00)

theorem coefficient_0838_0945 :
    rowColumnCheck integerGrams directData pair0838 945 = true :=
  row_decoded_column integerGrams directData pair0838 pair0945 945 pair_query0945.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0838 pair0945 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0838 pair0945 13 58 15 60 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0838.permutations
    pair_query0945.permutations (row_hnum_of_cached_queries integerGrams directData pair0838 pair0945 838 945 80 2 2 4 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0838
    pair_query0945 holo_map080 holo_dim2 holo_nums2 entry_holo2_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 15 60 58 136 1 23 39 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0886 ordered_query4078 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0959 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 60 15 58 216 3 3 4 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0931 ordered_query1063 mixed_map216
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 15 60 13 216 3 9 10 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3901 ordered_query4033 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0172 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 58 60 15 13 136 1 29 33 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3946 ordered_query1018 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1193 (by decide +kernel) )) scalar063_00)

theorem coefficient_0838_1285 :
    rowColumnCheck integerGrams directData pair0838 1285 = true :=
  row_decoded_column integerGrams directData pair0838 pair1285 1285 pair_query1285.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0838 pair1285 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0838 pair1285 13 58 22 64 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0838.permutations
    pair_query1285.permutations (row_hnum_of_cached_queries integerGrams directData pair0838 pair1285 838 1285 80 2 2 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0838
    pair_query1285 holo_map080 holo_dim2 holo_nums2 entry_holo2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 22 64 58 10 2 4 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0893 ordered_query4346 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    64 22 58 90 4 0 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0935 ordered_query1532 mixed_map090 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 22 64 13 90 4 3 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3908
    ordered_query4301 mixed_map090 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 64 22 13 10 2 7 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3950 ordered_query1487 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0209
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0838_1573 :
    rowColumnCheck integerGrams directData pair0838 1573 = true :=
  row_decoded_column integerGrams directData pair0838 pair1573 1573 pair_query1573.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0838 pair1573 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0838 pair1573 13 58 29 65 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0838.permutations
    pair_query1573.permutations (row_hnum_of_cached_queries integerGrams directData pair0838 pair1573 838 1573 80 2 2 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0838
    pair_query1573 holo_map080 holo_dim2 holo_nums2 entry_holo2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 29 65 58 42 2 4 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0900 ordered_query4413 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    65 29 58 122 4 0 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0936 ordered_query2001 mixed_map122 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 29 65 13 122 4 3 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3915
    ordered_query4368 mixed_map122 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 65 29 13 42 2 7 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3951 ordered_query1956 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0209
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0838_1812 :
    rowColumnCheck integerGrams directData pair0838 1812 = true :=
  row_decoded_column integerGrams directData pair0838 pair1812 1812 pair_query1812.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0838 pair1812 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0838 pair1812 13 58 36 66 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0838.permutations
    pair_query1812.permutations (row_hnum_of_cached_queries integerGrams directData pair0838 pair1812 838 1812 80 2 2 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0838
    pair_query1812 holo_map080 holo_dim2 holo_nums2 entry_holo2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 36 66 58 40 2 4 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0907 ordered_query4480 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0128 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 13 66 36 58 120 4 0 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0937 ordered_query2470 First066Data.first066_mixed_map120
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 36 66 13 120 4 3 5 6 1 1 (-2028164915325061554390167280)
    (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3922 ordered_query4435 First066Data.first066_mixed_map120 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0023 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 58 66 36 13 40 2 7 13 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3952 ordered_query2425
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0209 (by decide +kernel) )) scalar063_05)

theorem coefficient_0838_1829 :
    rowColumnCheck integerGrams directData pair0838 1829 = true :=
  row_decoded_column integerGrams directData pair0838 pair1829 1829 pair_query1829.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0838 pair1829 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0838 pair1829 13 58 37 53 0 0 0 0 0 pair_query0838.permutations pair_query1829.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0838 pair1829 838 1829 80 2 2 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0838 pair_query1829 holo_map080 holo_dim2 holo_nums2 entry_holo2_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    37 53 58 73 3 2 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0908 ordered_query3609 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0051 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 53 37 58 25 2 4 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0924 ordered_query2537 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 37 53 13 25 2 25 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3923 ordered_query3564 mixed_map025 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0713 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 53 37 13 73 3 16 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3939 ordered_query2492 mixed_map073
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0295 (by decide +kernel) )) scalar065_10)

theorem coefficient_0838_1938 :
    rowColumnCheck integerGrams directData pair0838 1938 = true :=
  row_decoded_column integerGrams directData pair0838 pair1938 1938 pair_query1938.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0838 pair1938 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0838 pair1938 13 58 41 52 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0838.permutations
    pair_query1938.permutations (row_hnum_of_cached_queries integerGrams directData pair0838 pair1938 838 1938 80 2 2 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0838
    pair_query1938 holo_map080 holo_dim2 holo_nums2 entry_holo2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 41 52 58 77 3 6 15 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0912 ordered_query3542 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    52 41 58 29 3 6 15 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0923 ordered_query2805 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 41 52 13 29 3 16 12 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3927
    ordered_query3497 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0300 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 52 41 13 77 3 16 12 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3938 ordered_query2760 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0300
    (by decide +kernel) )) scalar063_02)

theorem coefficient_0838_1962 :
    rowColumnCheck integerGrams directData pair0838 1962 = true :=
  row_decoded_column integerGrams directData pair0838 pair1962 1962 pair_query1962.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0838 pair1962 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0838
    pair1962 13 58 42 51 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0838.permutations pair_query1962.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0838 pair1962 838 1962 80 2 2 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0838 pair_query1962 holo_map080 holo_dim2
    holo_nums2 entry_holo2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 42 51 58 13 3 6 15 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0913
    ordered_query3475 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 51 42 58 93 3 6 15 18 (-1) (-1)
    11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0922 ordered_query2872 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0123
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 42 51 13 93 3 16 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3928 ordered_query3430
    mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0300 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 51 42 13 13 3 16 12 18 1 1 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3937 ordered_query2827 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0300 (by decide +kernel) )) scalar063_01)

theorem coefficient_0838_1982 :
    rowColumnCheck integerGrams directData pair0838 1982 = true :=
  row_decoded_column integerGrams directData pair0838 pair1982 1982 pair_query1982.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0838 pair1982 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0838 pair1982 13 58 43 47 0 0 0 0 0 pair_query0838.permutations pair_query1982.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0838 pair1982 838 1982 80 2 2 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0838 pair_query1982 holo_map080 holo_dim2 holo_nums2 entry_holo2_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    43 47 58 9 2 4 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0914 ordered_query3207 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0132 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 47 43 58 89 3 2 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0918 ordered_query2939 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 43 47 13 89 3 16 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3929 ordered_query3162 mixed_map089 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 47 43 13 9 2 25 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3933 ordered_query2894 mixed_map009
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0713 (by decide +kernel) )) scalar065_10)

theorem coefficient_0839_0258 :
    rowColumnCheck integerGrams directData pair0839 258 = true :=
  row_decoded_column integerGrams directData pair0839 pair0258 258 pair_query0258.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0839 pair0258 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0839 pair0258 13 59 3 63 0 0 0 0 0 pair_query0839.permutations pair_query0258.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0839 pair0258 839 258 208 3 4 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0839 pair_query0258 holo_map208 holo_dim3 holo_nums3 entry_holo3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 3
    63 59 200 2 18 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0874 ordered_query4280 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0520 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 63 3 59 24 2 4 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0934 ordered_query0260 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 3 63 13 24 2 18 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3956 ordered_query4234
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0517 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 63 3 13 200 2 7 9 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4016 ordered_query0214 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0205 (by decide +kernel) )) scalar065_10)

theorem coefficient_0839_0503 :
    rowColumnCheck integerGrams directData pair0839 503 = true :=
  row_decoded_column integerGrams directData pair0839 pair0503 503 pair_query0503.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0839 pair0503 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0839
    pair0503 13 59 7 62 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0839.permutations pair_query0503.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0839 pair0503 839 503 208 3 4 6 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0839 pair_query0503
    holo_map208 holo_dim3 holo_nums3 entry_holo3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 7 62 59 204 2 26 16 28 1 1 2556943669287072203584182165 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0878 ordered_query4213 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0744 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    62 7 59 28 3 6 4 18 1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0933 ordered_query0528 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 7 62 13 28 3 9 12 18 1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3960
    ordered_query4167 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 62 7 13 204 2 7 23 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4015 ordered_query0482 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0219
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0839_0732 :
    rowColumnCheck integerGrams directData pair0839 732 = true :=
  row_decoded_column integerGrams directData pair0839 pair0732 732 pair_query0732.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0839 pair0732 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0839 pair0732 13 59 11 61 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0839.permutations
    pair_query0732.permutations (row_hnum_of_cached_queries integerGrams directData pair0839 pair0732 839 732 208 3 4 5 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0839
    pair_query0732 holo_map208 holo_dim3 holo_nums3 entry_holo3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 11 61 59 140 2 26 16 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0882 ordered_query4146 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0744 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    61 11 59 92 3 6 4 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0932 ordered_query0796 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 11 61 13 92 3 9 12 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3964
    ordered_query4100 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 61 11 13 140 2 7 23 28 1 (-1)
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4014 ordered_query0750 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0219
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0839_0786 :
    rowColumnCheck integerGrams directData pair0839 786 = true :=
  row_decoded_column integerGrams directData pair0839 pair0786 786 pair_query0786.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0839 pair0786 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0839 pair0786 13 59 12 60 0 0 0 0 0 pair_query0839.permutations pair_query0786.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0839 pair0786 839 786 208 3 4 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0839 pair_query0786 holo_map208 holo_dim3 holo_nums3 entry_holo3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    12 60 59 8 1 13 39 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0883 ordered_query4079 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0559 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 60 12 59 216 3 3 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0931 ordered_query0863 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 12 60 13 216 3 8 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3965 ordered_query4033 mixed_map216 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 60 12 13 8 1 29 3 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4013 ordered_query0817 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1163 (by decide +kernel) )) scalar065_10)

theorem coefficient_0839_0839 :
    rowColumnCheck integerGrams directData pair0839 839 = true :=
  row_decoded_column integerGrams directData pair0839 pair0839 839 pair_query0839.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0839 pair0839 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0839
    pair0839 13 59 13 59 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0839.permutations pair_query0839.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0839 pair0839 839 839 208 3 4 4 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0839 pair_query0839 holo_map208
    holo_dim3 holo_nums3 entry_holo3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 13 59 59 0 0 13 59 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0884 ordered_query4012 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0930 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 59
    13 59 208 3 4 4 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0930 ordered_query0930 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 13 59 13 208 3 9 9 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3966
    ordered_query3966 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 59 13 13 0 0 59 13 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query4012 ordered_query0884 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3966 (by decide +kernel) )) scalar056_13)

theorem coefficient_0839_0891 :
    rowColumnCheck integerGrams directData pair0839 891 = true :=
  row_decoded_column integerGrams directData pair0839 pair0891 891 pair_query0891.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0839 pair0891 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0839
    pair0891 13 59 14 58 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0839.permutations pair_query0891.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0839 pair0891 839 891 208 3 4 3 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0839 pair_query0891
    holo_map208 holo_dim3 holo_nums3 entry_holo3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 14 58 59 128 1 33 39 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0885 ordered_query3945 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1359 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    58 14 59 80 2 2 3 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0929 ordered_query0997 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 14 58 13 80 2 12 11 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query3967 ordered_query3899 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0347 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 59 58 14 13 128 1 29 23 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query4011 ordered_query0951 mixed_map128 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1183 (by decide +kernel) )) scalar036_01)

theorem coefficient_0839_0942 :
    rowColumnCheck integerGrams directData pair0839 942 = true :=
  row_decoded_column integerGrams directData pair0839 pair0942 942 pair_query0942.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0839 pair0942 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0839 pair0942 13 59 15 57 0 0 0 0 0 pair_query0839.permutations pair_query0942.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0839 pair0942 839 942 208 3 4 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0839 pair_query0942 holo_map208 holo_dim3 holo_nums3 entry_holo3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    15 57 59 136 1 23 9 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0886 ordered_query3878 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0929 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 57 15 59 88 3 2 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0928 ordered_query1064 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 15 57 13 88 3 9 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3968 ordered_query3832 mixed_map088 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 57 15 13 136 1 19 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query4010 ordered_query1018
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0793 (by decide +kernel) )) scalar065_10)

theorem coefficient_0839_1913 :
    rowColumnCheck integerGrams directData pair0839 1913 = true :=
  row_decoded_column integerGrams directData pair0839 pair1913 1913 pair_query1913.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0839 pair1913 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0839 pair1913 13 59 40 53 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0839.permutations
    pair_query1913.permutations (row_hnum_of_cached_queries integerGrams directData pair0839 pair1913 839 1913 208 3 4 8 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0839
    pair_query1913 holo_map208 holo_dim3 holo_nums3 entry_holo3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 40 53 59 201 3 3 15 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query0911 ordered_query3610 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    53 40 59 25 2 4 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0924 ordered_query2739 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 40 53 13 25 2 26 13 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3993
    ordered_query3564 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0741 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 53 40 13 201 3 16 10 18 1 (-1)
    23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query4006 ordered_query2693 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0298
    (by decide +kernel) )) scalar056_01)

theorem coefficient_0839_1985 :
    rowColumnCheck integerGrams directData pair0839 1985 = true :=
  row_decoded_column integerGrams directData pair0839 pair1985 1985 pair_query1985.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0839 pair1985 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0839
    pair1985 13 59 43 50 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0839.permutations pair_query1985.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0839 pair1985 839 1985 208 3 4 7 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0839 pair_query1985
    holo_map208 holo_dim3 holo_nums3 entry_holo3_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 43 50 59 9 2 4 23 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0914 ordered_query3409 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 50 43 59 217 3 3 15 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0921 ordered_query2940 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0069
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 43 50 13 217 3 16 10 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3996 ordered_query3363
    mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 50 43 13 9 2 26 13 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4003 ordered_query2894 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0741 (by decide +kernel) )) scalar056_06)

theorem coefficient_0840_0194 :
    rowColumnCheck integerGrams directData pair0840 194 = true :=
  row_decoded_column integerGrams directData pair0840 pair0194 194 pair_query0194.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0840 pair0194 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0840 pair0194 13 60 2 63 0 0 0 0 0 pair_query0840.permutations pair_query0194.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0840 pair0194 840 194 216 3 3 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0840 pair_query0194 holo_map216 holo_dim3 holo_nums3 entry_holo3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 2
    63 60 192 2 19 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0873 ordered_query4281 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0548 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 63 2 60 24 2 4 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0934 ordered_query0194 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 2 63 13 24 2 19 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4022 ordered_query4234
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0545 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 63 2 13 192 2 7 8 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4083 ordered_query0147 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0204 (by decide +kernel) )) scalar065_10)

theorem coefficient_0840_0443 :
    rowColumnCheck integerGrams directData pair0840 443 = true :=
  row_decoded_column integerGrams directData pair0840 pair0443 443 pair_query0443.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0840 pair0443 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0840 pair0443 13 60 6 62 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0840.permutations
    pair_query0443.permutations (row_hnum_of_cached_queries integerGrams directData pair0840 pair0443 840 443 216 3 3 6 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0840
    pair_query0443 holo_map216 holo_dim3 holo_nums3 entry_holo3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 6 62 60 196 2 27 16 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0877 ordered_query4214 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0772 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    62 6 60 28 3 6 3 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0933 ordered_query0462 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 6 62 13 28 3 10 12 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query4026
    ordered_query4167 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 62 6 13 196 2 7 22 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4082 ordered_query0415 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0218
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0840_0676 :
    rowColumnCheck integerGrams directData pair0840 676 = true :=
  row_decoded_column integerGrams directData pair0840 pair0676 676 pair_query0676.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0840 pair0676 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0840
    pair0676 13 60 10 61 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0840.permutations pair_query0676.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0840 pair0676 840 676 216 3 3 5 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0840 pair_query0676
    holo_map216 holo_dim3 holo_nums3 entry_holo3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 10 61 60 132 2 27 16 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0881 ordered_query4147 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0772 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    61 10 60 92 3 6 3 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0932 ordered_query0730 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 10 61 13 92 3 10 12 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4030
    ordered_query4100 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 61 10 13 132 2 7 22 28 1 (-1)
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4081 ordered_query0683 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0218
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0840_0785 :
    rowColumnCheck integerGrams directData pair0840 785 = true :=
  row_decoded_column integerGrams directData pair0840 pair0785 785 pair_query0785.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0840 pair0785 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0840 pair0785 13 60 12 59 0 0 0 0 0 pair_query0840.permutations pair_query0785.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0840 pair0785 840 785 216 3 3 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0840 pair_query0785 holo_map216 holo_dim3 holo_nums3 entry_holo3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    12 59 60 8 1 13 29 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0883 ordered_query4013 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0549 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 59 12 60 208 3 4 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0930 ordered_query0864 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 12 59 13 208 3 8 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4032 ordered_query3966 mixed_map208 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 59 12 13 8 1 39 3 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4079 ordered_query0817 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1563 (by decide +kernel) )) scalar065_10)

theorem coefficient_0840_0840 :
    rowColumnCheck integerGrams directData pair0840 840 = true :=
  row_decoded_column integerGrams directData pair0840 pair0840 840 pair_query0840.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0840 pair0840 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0840
    pair0840 13 60 13 60 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0840.permutations pair_query0840.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0840 pair0840 840 840 216 3 3 3 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0840 pair_query0840 holo_map216
    holo_dim3 holo_nums3 entry_holo3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 13 60 60 0 0 13 60 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0884 ordered_query4080 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0931 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 60
    13 60 216 3 3 3 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0931 ordered_query0931 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 13 60 13 216 3 10 10 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query4033
    ordered_query4033 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 60 13 13 0 0 60 13 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query4080 ordered_query0884 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_4033 (by decide +kernel) )) scalar056_13)

theorem coefficient_0840_0890 :
    rowColumnCheck integerGrams directData pair0840 890 = true :=
  row_decoded_column integerGrams directData pair0840 pair0890 890 pair_query0890.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0840 pair0890 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0840 pair0890 13 60 14 57 0 0 0 0 0 pair_query0840.permutations pair_query0890.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0840 pair0890 840 890 216 3 3 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0840 pair_query0890 holo_map216 holo_dim3 holo_nums3 entry_holo3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    14 57 60 128 1 33 9 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0885 ordered_query3879 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1329 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 57 14 60 88 3 2 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0928 ordered_query0998 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 14 57 13 88 3 10 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4034 ordered_query3832 mixed_map088 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 57 14 13 128 1 19 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query4077 ordered_query0951
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0783 (by decide +kernel) )) scalar065_10)

theorem coefficient_0840_0943 :
    rowColumnCheck integerGrams directData pair0840 943 = true :=
  row_decoded_column integerGrams directData pair0840 pair0943 943 pair_query0943.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0840 pair0943 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0840
    pair0943 13 60 15 58 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0840.permutations pair_query0943.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0840 pair0943 840 943 216 3 3 4 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0840 pair_query0943
    holo_map216 holo_dim3 holo_nums3 entry_holo3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 15 58 60 136 1 23 29 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0886 ordered_query3946 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0949 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    58 15 60 80 2 2 4 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0929 ordered_query1065 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 15 58 13 80 2 13 11 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query4035 ordered_query3899 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0375 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 60 58 15 13 136 1 39 33 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query4078 ordered_query1018 mixed_map136 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1593 (by decide +kernel) )) scalar036_01)

theorem coefficient_0840_1886 :
    rowColumnCheck integerGrams directData pair0840 1886 = true :=
  row_decoded_column integerGrams directData pair0840 pair1886 1886 pair_query1886.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0840 pair1886 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0840
    pair1886 13 60 39 53 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0840.permutations pair_query1886.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0840 pair1886 840 1886 216 3 3 8 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0840 pair_query1886
    holo_map216 holo_dim3 holo_nums3 entry_holo3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 39 53 60 193 3 4 15 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query0910 ordered_query3611 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    53 39 60 25 2 4 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0924 ordered_query2673 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 39 53 13 25 2 27 13 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4059
    ordered_query3564 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0769 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 53 39 13 193 3 16 9 18 1 (-1)
    (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4073 ordered_query2626 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0297
    (by decide +kernel) )) scalar056_05)

theorem coefficient_0840_1984 :
    rowColumnCheck integerGrams directData pair0840 1984 = true :=
  row_decoded_column integerGrams directData pair0840 pair1984 1984 pair_query1984.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0840 pair1984 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0840 pair1984 13 60 43 49 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0840.permutations
    pair_query1984.permutations (row_hnum_of_cached_queries integerGrams directData pair0840 pair1984 840 1984 216 3 3 7 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0840
    pair_query1984 holo_map216 holo_dim3 holo_nums3 entry_holo3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 43 49 60 9 2 4 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0914 ordered_query3343 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    49 43 60 209 3 4 15 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0920 ordered_query2941 mixed_map209 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 43 49 13 209 3 16 9 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query4063 ordered_query3296 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0297 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60
    49 43 13 9 2 27 13 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4069 ordered_query2894 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0769 (by decide +kernel) )) scalar056_02)

theorem coefficient_0841_0128 :
    rowColumnCheck integerGrams directData pair0841 128 = true :=
  row_decoded_column integerGrams directData pair0841 pair0128 128 pair_query0128.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0841 pair0128 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0841 pair0128 13 61 1 62 0 0 0 0 0 pair_query0841.permutations pair_query0128.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0841 pair0128 841 128 92 3 6 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0841 pair_query0128 holo_map092 holo_dim3 holo_nums3 entry_holo3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 1
    62 61 64 1 11 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0872 ordered_query4215 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0469 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 62 1 61 28 3 6 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0933 ordered_query0128 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 1 62 13 28 3 11 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4088 ordered_query4167 mixed_map028 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 62 1 13 64 1 39 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4149 ordered_query0080 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1561 (by decide +kernel) )) scalar065_10)

theorem coefficient_0841_0383 :
    rowColumnCheck integerGrams directData pair0841 383 = true :=
  row_decoded_column integerGrams directData pair0841 pair0383 383 pair_query0383.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0841 pair0383 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0841
    pair0383 13 61 5 63 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0841.permutations pair_query0383.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0841 pair0383 841 383 92 3 6 5 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0841 pair_query0383
    holo_map092 holo_dim3 holo_nums3 entry_holo3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 5 63 61 68 1 31 39 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0876 ordered_query4282 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1279 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    63 5 61 24 2 4 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0934 ordered_query0396 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 5 63 13 24 2 11 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query4092 ordered_query4234 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0321 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 61 63 5 13 68 1 29 21 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query4150 ordered_query0348 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1181 (by decide +kernel) )) scalar036_01)

theorem coefficient_0841_0558 :
    rowColumnCheck integerGrams directData pair0841 558 = true :=
  row_decoded_column integerGrams directData pair0841 pair0558 558 pair_query0558.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0841 pair0558 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0841 pair0558 13 61 8 58 0 0 0 0 0 pair_query0841.permutations pair_query0558.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0841 pair0558 841 558 92 3 6 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0841 pair_query0558 holo_map092 holo_dim3 holo_nums3 entry_holo3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 8
    58 61 12 2 25 7 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0879 ordered_query3947 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0707 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 13 58 8 61 80 2 2 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0929 ordered_query0597 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 8 58 13 80 2 19 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4095 ordered_query3899 First066Data.first066_mixed_map080
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0543 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 58 8 13 12 2 16 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4145
    ordered_query0549 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0468 (by decide +kernel) )) scalar065_10)

theorem coefficient_0841_0615 :
    rowColumnCheck integerGrams directData pair0841 615 = true :=
  row_decoded_column integerGrams directData pair0841 pair0615 615 pair_query0615.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0841 pair0615 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0841 pair0615 13 61 9 57 0 0 0 0 0 pair_query0841.permutations pair_query0615.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0841 pair0615 841 615 92 3 6 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0841 pair_query0615 holo_map092 holo_dim3 holo_nums3 entry_holo3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 9
    57 61 4 1 31 9 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0880 ordered_query3880 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1249 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 13 57 9 61 88 3 2 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0928 ordered_query0664 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0041
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 9 57 13 88 3 13 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4096 ordered_query3832 mixed_map088 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 57 9 13 4 1 19 21 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4144 ordered_query0616 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0781 (by decide +kernel) )) scalar065_10)

theorem coefficient_0841_0675 :
    rowColumnCheck integerGrams directData pair0841 675 = true :=
  row_decoded_column integerGrams directData pair0841 pair0675 675 pair_query0675.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0841 pair0675 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0841
    pair0675 13 61 10 60 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0841.permutations pair_query0675.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0841 pair0675 841 675 92 3 6 3 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0841 pair_query0675 holo_map092
    holo_dim3 holo_nums3 entry_holo3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 10 60 61 132 2 27 7 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0881 ordered_query4081 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0763 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 60 10 61 216 3 3 5 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0931 ordered_query0731 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0059
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 10 60 13 216 3 13 10 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4097 ordered_query4033
    mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 60 10 13 132 2 16 22 28 1 (-1)
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4147 ordered_query0683 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0470
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0841_0730 :
    rowColumnCheck integerGrams directData pair0841 730 = true :=
  row_decoded_column integerGrams directData pair0841 pair0730 730 pair_query0730.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0841 pair0730 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0841 pair0730 13 61 11 59 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0841.permutations
    pair_query0730.permutations (row_hnum_of_cached_queries integerGrams directData pair0841 pair0730 841 730 92 3 6 4 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0841
    pair_query0730 holo_map092 holo_dim3 holo_nums3 entry_holo3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 11 59 61 140 2 26 7 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0882 ordered_query4014 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0735 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    59 11 61 208 3 4 5 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0930 ordered_query0798 mixed_map208 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 11 59 13 208 3 13 9 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query4098 ordered_query3966 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0243 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61
    59 11 13 140 2 16 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4146 ordered_query0750 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0471 (by decide +kernel) )) scalar056_02)

theorem coefficient_0841_0841 :
    rowColumnCheck integerGrams directData pair0841 841 = true :=
  row_decoded_column integerGrams directData pair0841 pair0841 841 pair_query0841.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0841 pair0841 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0841
    pair0841 13 61 13 61 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0841.permutations pair_query0841.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0841 pair0841 841 841 92 3 6 6 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0841 pair_query0841 holo_map092
    holo_dim3 holo_nums3 entry_holo3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 13 61 61 0 0 13 61 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0884 ordered_query4148 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0932 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 61
    13 61 92 3 6 6 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0932 ordered_query0932 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 13 61 13 92 3 12 12 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query4100
    ordered_query4100 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 61 13 13 0 0 61 13 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query4148 ordered_query0884 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_4100 (by decide +kernel) )) scalar056_13)

theorem coefficient_0841_1857 :
    rowColumnCheck integerGrams directData pair0841 1857 = true :=
  row_decoded_column integerGrams directData pair0841 pair1857 1857 pair_query1857.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0841 pair1857 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0841
    pair1857 13 61 38 52 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0841.permutations pair_query1857.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0841 pair1857 841 1857 92 3 6 8 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0841 pair_query1857
    holo_map092 holo_dim3 holo_nums3 entry_holo3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 38 52 61 65 2 2 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0909 ordered_query3545 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    52 38 61 29 3 6 14 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0923 ordered_query2607 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 38 52 13 29 3 17 12 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4125
    ordered_query3497 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 52 38 13 65 2 27 11 28 (-1) 1
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4139 ordered_query2559 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0767
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0841_1959 :
    rowColumnCheck integerGrams directData pair0841 1959 = true :=
  row_decoded_column integerGrams directData pair0841 pair1959 1959 pair_query1959.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0841 pair1959 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0841 pair1959 13 61 42 48 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0841.permutations
    pair_query1959.permutations (row_hnum_of_cached_queries integerGrams directData pair0841 pair1959 841 1959 92 3 6 7 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0841
    pair_query1959 holo_map092 holo_dim3 holo_nums3 entry_holo3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 42 48 61 13 3 6 14 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query0913 ordered_query3277 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    48 42 61 81 2 2 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0919 ordered_query2875 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 42 48 13 81 2 27 11 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4129
    ordered_query3229 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0767 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 48 42 13 13 3 17 12 18 1 1
    (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query4135 ordered_query2827 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0318
    (by decide +kernel) )) scalar056_01)

theorem coefficient_0842_0127 :
    rowColumnCheck integerGrams directData pair0842 127 = true :=
  row_decoded_column integerGrams directData pair0842 pair0127 127 pair_query0127.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0842 pair0127 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0842 pair0127 13 62 1 61 0 0 0 0 0 pair_query0842.permutations pair_query0127.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0842 pair0127 842 127 28 3 6 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0842 pair_query0127 holo_map028 holo_dim3 holo_nums3 entry_holo3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 1 61
    62 64 1 11 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0872 ordered_query4149 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0479 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 61 1 62 92 3 6 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0932 ordered_query0129 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 1 61 13 92 3 11 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4155 ordered_query4100 mixed_map092 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 61 1 13 64 1 29 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4215 ordered_query0080 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1161 (by decide +kernel) )) scalar065_10)

theorem coefficient_0842_0316 :
    rowColumnCheck integerGrams directData pair0842 316 = true :=
  row_decoded_column integerGrams directData pair0842 pair0316 316 pair_query0316.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0842 pair0316 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0842 pair0316 13 62 4 58 0 0 0 0 0 pair_query0842.permutations pair_query0316.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0842 pair0316 842 316 28 3 6 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0842 pair_query0316 holo_map028 holo_dim3 holo_nums3 entry_holo3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 4 58
    62 76 2 25 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0875 ordered_query3948 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0707 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 13 58 4 62 80 2 2 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0929 ordered_query0330 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 4 58 13 80 2 18 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4158 ordered_query3899 First066Data.first066_mixed_map080
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0515 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 58 4 13 76 2 16 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2
    ordered_query4212 ordered_query0281 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0468 (by decide +kernel) )) scalar065_10)

theorem coefficient_0842_0377 :
    rowColumnCheck integerGrams directData pair0842 377 = true :=
  row_decoded_column integerGrams directData pair0842 pair0377 377 pair_query0377.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0842 pair0377 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0842 pair0377 13 62 5 57 0 0 0 0 0 pair_query0842.permutations pair_query0377.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0842 pair0377 842 377 28 3 6 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0842 pair_query0377 holo_map028 holo_dim3 holo_nums3 entry_holo3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 5 57
    62 68 1 31 9 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0876 ordered_query3881 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1249 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 13 57 5 62 88 3 2 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0928 ordered_query0397 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0042
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 5 57 13 88 3 12 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4159 ordered_query3832 mixed_map088 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 57 5 13 68 1 19 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query4211 ordered_query0348 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0781 (by decide +kernel) )) scalar065_10)

theorem coefficient_0842_0441 :
    rowColumnCheck integerGrams directData pair0842 441 = true :=
  row_decoded_column integerGrams directData pair0842 pair0441 441 pair_query0441.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0842 pair0441 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0842 pair0441 13 62 6 60 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0842.permutations
    pair_query0441.permutations (row_hnum_of_cached_queries integerGrams directData pair0842 pair0441 842 441 28 3 6 3 9 1 1 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0842
    pair_query0441 holo_map028 holo_dim3 holo_nums3 entry_holo3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 6 60 62 196 2 27 7 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0877 ordered_query4082 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0763 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    60 6 62 216 3 3 6 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0931 ordered_query0464 mixed_map216 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 6 60 13 216 3 12 10 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query4160 ordered_query4033 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62
    60 6 13 196 2 16 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4214 ordered_query0415 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0470 (by decide +kernel) )) scalar056_02)

theorem coefficient_0842_0500 :
    rowColumnCheck integerGrams directData pair0842 500 = true :=
  row_decoded_column integerGrams directData pair0842 pair0500 500 pair_query0500.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0842 pair0500 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0842
    pair0500 13 62 7 59 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0842.permutations pair_query0500.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0842 pair0500 842 500 28 3 6 4 9 1 1 (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0842 pair_query0500 holo_map028
    holo_dim3 holo_nums3 entry_holo3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 7 59 62 204 2 26 7 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0878 ordered_query4015 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0735 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 59 7 62 208 3 4 6 18 (-1)
    (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0930 ordered_query0531 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0078
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 7 59 13 208 3 12 9 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4161 ordered_query3966
    mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 59 7 13 204 2 16 23 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4213 ordered_query0482 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0471 (by decide +kernel) )) scalar056_06)

theorem coefficient_0842_0621 :
    rowColumnCheck integerGrams directData pair0842 621 = true :=
  row_decoded_column integerGrams directData pair0842 pair0621 621 pair_query0621.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0842 pair0621 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0842
    pair0621 13 62 9 63 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0842.permutations pair_query0621.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0842 pair0621 842 621 28 3 6 5 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0842 pair_query0621 holo_map028
    holo_dim3 holo_nums3 entry_holo3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 9 63 62 4 1 31 39 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query0880 ordered_query4283 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1279 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 63 9 62 24 2 4 3 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0934 ordered_query0665 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 9 63 13 24 2 12 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query4163
    ordered_query4234 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0349 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 63 9 13 4 1 29 21 40
    1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query4217 ordered_query0616 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1181
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0842_0842 :
    rowColumnCheck integerGrams directData pair0842 842 = true :=
  row_decoded_column integerGrams directData pair0842 pair0842 842 pair_query0842.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0842 pair0842 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0842
    pair0842 13 62 13 62 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0842.permutations pair_query0842.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0842 pair0842 842 842 28 3 6 6 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0842 pair_query0842 holo_map028 holo_dim3
    holo_nums3 entry_holo3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 13 62 62 0 0 13 62 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query0884
    ordered_query4216 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0933 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 62 13 62 28 3 6 6 18
    1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0933 ordered_query0933 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0114
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 13 62 13 28 3 12 12 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query4167 ordered_query4167
    mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 62 13 13 0 0 62 13 67 1 1 5690296604711284224740761680
    5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query4216 ordered_query0884 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4167 (by decide +kernel) ))
    scalar056_13)

theorem coefficient_0842_1856 :
    rowColumnCheck integerGrams directData pair0842 1856 = true :=
  row_decoded_column integerGrams directData pair0842 pair1856 1856 pair_query1856.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0842 pair1856 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0842 pair1856 13 62 38 51 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0842.permutations
    pair_query1856.permutations (row_hnum_of_cached_queries integerGrams directData pair0842 pair1856 842 1856 28 3 6 8 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0842
    pair_query1856 holo_map028 holo_dim3 holo_nums3 entry_holo3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 38 51 62 65 2 2 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0909 ordered_query3479 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    51 38 62 93 3 6 14 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0922 ordered_query2608 mixed_map093 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 38 51 13 93 3 17 12 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query4192 ordered_query3430 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62
    51 38 13 65 2 26 11 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4205 ordered_query2559 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0739 (by decide +kernel) )) scalar056_02)

theorem coefficient_0842_1934 :
    rowColumnCheck integerGrams directData pair0842 1934 = true :=
  row_decoded_column integerGrams directData pair0842 pair1934 1934 pair_query1934.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0842 pair1934 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0842
    pair1934 13 62 41 48 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0842.permutations pair_query1934.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0842 pair1934 842 1934 28 3 6 7 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0842 pair_query1934 holo_map028
    holo_dim3 holo_nums3 entry_holo3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 41 48 62 77 3 6 14 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query0912 ordered_query3278 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 48 41 62 81 2 2 23 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0919 ordered_query2809 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0079
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 41 48 13 81 2 26 11 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4195 ordered_query3229 mixed_map081
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0739 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 48 41 13 77 3 17 12 18 1 (-1) (-23290947369021169875057275970)
    23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4202 ordered_query2760 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0318 (by decide +kernel) )) scalar056_05)

theorem coefficient_0843_0058 :
    rowColumnCheck integerGrams directData pair0843 58 = true :=
  row_decoded_column integerGrams directData pair0843 pair0058 58 pair_query0058.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0843 pair0058 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0843 pair0058 13 63 0 58 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0843.permutations
    pair_query0058.permutations (row_hnum_of_cached_queries integerGrams directData pair0843 pair0058 843 58 24 2 4 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0843
    pair_query0058 holo_map024 holo_dim2 holo_nums2 entry_holo2_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 0 58 63 72 2 17 7 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0871 ordered_query3949 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0483 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    58 0 63 80 2 2 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0929 ordered_query0063 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 0 58 13 80 2 17 11 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query4221 ordered_query3899 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0487 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 63 58 0 13 72 2 16 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query4279 ordered_query0013 mixed_map072 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0448 (by decide +kernel) )) scalar063_04)

theorem coefficient_0843_0123 :
    rowColumnCheck integerGrams directData pair0843 123 = true :=
  row_decoded_column integerGrams directData pair0843 pair0123 123 pair_query0123.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0843 pair0123 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0843 pair0123 13 63 1 57 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0843.permutations
    pair_query0123.permutations (row_hnum_of_cached_queries integerGrams directData pair0843 pair0123 843 123 24 2 4 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0843
    pair_query0123 holo_map024 holo_dim2 holo_nums2 entry_holo2_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 1 57 63 64 1 11 9 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0872 ordered_query3882 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0449 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    57 1 63 88 3 2 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0928 ordered_query0130 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 1 57 13 88 3 11 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query4222
    ordered_query3832 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 57 1 13 64 1 19 1 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query4278 ordered_query0080 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0761
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0843_0191 :
    rowColumnCheck integerGrams directData pair0843 191 = true :=
  row_decoded_column integerGrams directData pair0843 pair0191 191 pair_query0191.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0843 pair0191 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0843 pair0191 13 63 2 60 0 0 0 0 0 pair_query0843.permutations pair_query0191.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0843 pair0191 843 191 24 2 4 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0843 pair_query0191 holo_map024 holo_dim2 holo_nums2 entry_holo2_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 2 60
    63 192 2 19 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0873 ordered_query4083 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0539 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 60 2 63 216 3 3 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0931 ordered_query0197 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 2 60 13 216 3 11 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4223 ordered_query4033 mixed_map216 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 60 2 13 192 2 16 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4281 ordered_query0147 mixed_map192
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0456 (by decide +kernel) )) scalar065_10)

theorem coefficient_0843_0254 :
    rowColumnCheck integerGrams directData pair0843 254 = true :=
  row_decoded_column integerGrams directData pair0843 pair0254 254 pair_query0254.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0843 pair0254 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0843 pair0254 13 63 3 59 0 0 0 0 0 pair_query0843.permutations pair_query0254.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0843 pair0254 843 254 24 2 4 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0843 pair_query0254 holo_map024 holo_dim2 holo_nums2 entry_holo2_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 3 59
    63 200 2 18 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0874 ordered_query4016 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0511 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 59 3 63 208 3 4 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0930 ordered_query0264 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 3 59 13 208 3 11 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4224 ordered_query3966 mixed_map208 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 59 3 13 200 2 16 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4280 ordered_query0214 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0457 (by decide +kernel) )) scalar065_10)

theorem coefficient_0843_0381 :
    rowColumnCheck integerGrams directData pair0843 381 = true :=
  row_decoded_column integerGrams directData pair0843 pair0381 381 pair_query0381.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0843 pair0381 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0843 pair0381 13 63 5 61 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0843.permutations
    pair_query0381.permutations (row_hnum_of_cached_queries integerGrams directData pair0843 pair0381 843 381 24 2 4 2 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0843
    pair_query0381 holo_map024 holo_dim2 holo_nums2 entry_holo2_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 5 61 63 68 1 31 29 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0876 ordered_query4150 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1269 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 61 5 63 92 3 6 5 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0932 ordered_query0398 mixed_map092
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 5 61 13 92 3 13 12 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query4226 ordered_query4100 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0246 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 63 61 5 13 68 1 39 21 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query4282 ordered_query0348 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1581 (by decide +kernel) )) scalar063_00)

theorem coefficient_0843_0620 :
    rowColumnCheck integerGrams directData pair0843 620 = true :=
  row_decoded_column integerGrams directData pair0843 pair0620 620 pair_query0620.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0843 pair0620 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0843 pair0620 13 63 9 62 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0843.permutations
    pair_query0620.permutations (row_hnum_of_cached_queries integerGrams directData pair0843 pair0620 843 620 24 2 4 3 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0843
    pair_query0620 holo_map024 holo_dim2 holo_nums2 entry_holo2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 9 62 63 4 1 31 29 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query0880 ordered_query4217 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1269 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    62 9 63 28 3 6 5 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0933 ordered_query0666 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 9 62 13 28 3 13 12 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query4230
    ordered_query4167 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0246 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 62 9 13 4 1 39 21 40 1 1
    (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query4283 ordered_query0616 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1581
    (by decide +kernel) )) scalar063_00)

theorem coefficient_0843_0843 :
    rowColumnCheck integerGrams directData pair0843 843 = true :=
  row_decoded_column integerGrams directData pair0843 pair0843 843 pair_query0843.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0843 pair0843 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0843
    pair0843 13 63 13 63 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0843.permutations pair_query0843.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0843 pair0843 843 843 24 2 4 4 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0843 pair_query0843 holo_map024 holo_dim2
    holo_nums2 entry_holo2_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 13 63 63 0 0 13 63 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query0884
    ordered_query4284 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0934 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 63 13 63 24 2 4 4 28
    1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0934 ordered_query0934 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 13 63 13 24 2 13 13 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query4234
    ordered_query4234 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0377 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 63 13 13 0 0 63 13 67
    1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query4284 ordered_query0884 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_4234 (by decide +kernel) )) scalar063_06)

theorem coefficient_0843_1050 :
    rowColumnCheck integerGrams directData pair0843 1050 = true :=
  row_decoded_column integerGrams directData pair0843 pair1050 1050 pair_query1050.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0843 pair1050 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0843 pair1050 13 63 17 64 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0843.permutations
    pair_query1050.permutations (row_hnum_of_cached_queries integerGrams directData pair0843 pair1050 843 1050 24 2 4 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0843
    pair_query1050 holo_map024 holo_dim2 holo_nums2 entry_holo2_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 17 64 63 66 2 2 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0888 ordered_query4351 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    64 17 63 90 4 0 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0935 ordered_query1202 mixed_map090 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 17 64 13 90 4 4 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query4238
    ordered_query4301 mixed_map090 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 64 17 13 66 2 7 11 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4285 ordered_query1152 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0207
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0843_1373 :
    rowColumnCheck integerGrams directData pair0843 1373 = true :=
  row_decoded_column integerGrams directData pair0843 pair1373 1373 pair_query1373.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0843 pair1373 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0843 pair1373 13 63 24 65 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0843.permutations
    pair_query1373.permutations (row_hnum_of_cached_queries integerGrams directData pair0843 pair1373 843 1373 24 2 4 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0843
    pair_query1373 holo_map024 holo_dim2 holo_nums2 entry_holo2_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 24 65 63 98 2 2 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0895 ordered_query4418 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    65 24 63 122 4 0 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0936 ordered_query1671 mixed_map122 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 24 65 13 122 4 4 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query4245
    ordered_query4368 mixed_map122 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 65 24 13 98 2 7 11 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4286 ordered_query1621 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0207
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0843_1647 :
    rowColumnCheck integerGrams directData pair0843 1647 = true :=
  row_decoded_column integerGrams directData pair0843 pair1647 1647 pair_query1647.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0843 pair1647 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0843 pair1647 13 63 31 66 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0843.permutations
    pair_query1647.permutations (row_hnum_of_cached_queries integerGrams directData pair0843 pair1647 843 1647 24 2 4 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0843
    pair_query1647 holo_map024 holo_dim2 holo_nums2 entry_holo2_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 31 66 63 96 2 2 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0902 ordered_query4485 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0072 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 13 66 31 63 120 4 0 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0937 ordered_query2140 First066Data.first066_mixed_map120
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 31 66 13 120 4 4 5 6 1 1 (-2028164915325061554390167280)
    (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query4252 ordered_query4435 First066Data.first066_mixed_map120 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0029 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 63 66 31 13 96 2 7 11 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4287 ordered_query2090
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0207 (by decide +kernel) )) scalar063_05)

theorem coefficient_0843_1824 :
    rowColumnCheck integerGrams directData pair0843 1824 = true :=
  row_decoded_column integerGrams directData pair0843 pair1824 1824 pair_query1824.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0843 pair1824 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0843 pair1824 13 63 37 48 0 0 0 0 0 pair_query0843.permutations pair_query1824.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0843 pair1824 843 1824 24 2 4 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0843 pair_query1824 holo_map024 holo_dim2 holo_nums2 entry_holo2_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    37 48 63 73 3 2 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0908 ordered_query3279 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0050 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 48 37 63 81 2 2 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0919 ordered_query2542 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 37 48 13 81 2 25 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4258 ordered_query3229 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0711 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 48 37 13 73 3 17 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4269 ordered_query2492 mixed_map073
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0313 (by decide +kernel) )) scalar065_10)

theorem coefficient_0843_1852 :
    rowColumnCheck integerGrams directData pair0843 1852 = true :=
  row_decoded_column integerGrams directData pair0843 pair1852 1852 pair_query1852.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0843 pair1852 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0843 pair1852 13 63 38 47 0 0 0 0 0 pair_query0843.permutations pair_query1852.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0843 pair1852 843 1852 24 2 4 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0843 pair_query1852 holo_map024 holo_dim2 holo_nums2 entry_holo2_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    38 47 63 65 2 2 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0909 ordered_query3212 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0076 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 47 38 63 89 3 2 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0918 ordered_query2609 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 38 47 13 89 3 17 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4259 ordered_query3162 mixed_map089 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0313 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 47 38 13 65 2 25 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4268 ordered_query2559 mixed_map065
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0711 (by decide +kernel) )) scalar065_10)

theorem coefficient_0843_1883 :
    rowColumnCheck integerGrams directData pair0843 1883 = true :=
  row_decoded_column integerGrams directData pair0843 pair1883 1883 pair_query1883.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0843 pair1883 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0843 pair1883 13 63 39 50 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0843.permutations
    pair_query1883.permutations (row_hnum_of_cached_queries integerGrams directData pair0843 pair1883 843 1883 24 2 4 13 14 1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0843
    pair_query1883 holo_map024 holo_dim2 holo_nums2 entry_holo2_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 39 50 63 193 3 4 14 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0910 ordered_query3413 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    50 39 63 217 3 3 14 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0921 ordered_query2676 mixed_map217 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 39 50 13 217 3 17 10 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query4260 ordered_query3363 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0316 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63
    50 39 13 193 3 17 9 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4271 ordered_query2626 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0315 (by decide +kernel) )) scalar063_02)

theorem coefficient_0843_1909 :
    rowColumnCheck integerGrams directData pair0843 1909 = true :=
  row_decoded_column integerGrams directData pair0843 pair1909 1909 pair_query1909.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0843 pair1909 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0843
    pair1909 13 63 40 49 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0843.permutations pair_query1909.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0843 pair1909 843 1909 24 2 4 12 14 1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0843 pair_query1909 holo_map024
    holo_dim2 holo_nums2 entry_holo2_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 40 49 63 201 3 3 14 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0911 ordered_query3346 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 49 40 63 209 3 4 14 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0920 ordered_query2743 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0086
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 40 49 13 209 3 17 9 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4261 ordered_query3296
    mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0315 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 49 40 13 201 3 17 10 18 1 (-1)
    (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4270 ordered_query2693 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0316
    (by decide +kernel) )) scalar063_01)

theorem coefficient_0844_0844 :
    rowColumnCheck integerGrams directData pair0844 844 = true :=
  row_decoded_column integerGrams directData pair0844 pair0844 844 pair_query0844.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0844 pair0844 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0844
    pair0844 13 64 13 64 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query0844.permutations pair_query0844.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0844 pair0844 844 844 90 4 0 0 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query0844 pair_query0844 holo_map090 holo_dim4
    holo_nums4 entry_holo4_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 13 64 64 0 0 13 64 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query0884
    ordered_query4352 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0935 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 64 13 64 90 4 0 0 6 1
    1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query0935 ordered_query0935 mixed_map090 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0000
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 13 64 13 90 4 5 5 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query4301 ordered_query4301 mixed_map090
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 64 13 13 0 0 64 13 67 1 1 13743890119765357551499506552
    13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query4352 ordered_query0884 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4301 (by decide +kernel) ))
    scalar036_04)

theorem coefficient_0844_1049 :
    rowColumnCheck integerGrams directData pair0844 1049 = true :=
  row_decoded_column integerGrams directData pair0844 pair1049 1049 pair_query1049.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0844 pair1049 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0844
    pair1049 13 64 17 63 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0844.permutations pair_query1049.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0844 pair1049 844 1049 90 4 0 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0844 pair_query1049 holo_map090
    holo_dim4 holo_nums4 entry_holo4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 17 63 64 66 2 2 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0888 ordered_query4285 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 63 17 64 24 2 4 5 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0934 ordered_query1203 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 17 63 13 24 2 14 13 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4305
    ordered_query4234 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0405 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 63 17 13 66 2 16 11
    28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4351 ordered_query1152 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0459
    (by decide +kernel) )) scalar036_00)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
