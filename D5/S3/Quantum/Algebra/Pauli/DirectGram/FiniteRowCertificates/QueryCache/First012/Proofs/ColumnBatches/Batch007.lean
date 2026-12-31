/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First012/Proofs/ColumnBatches/Batch007
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First012/Proofs/ColumnBatches/Batch007.coefficient_0773_1839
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Entries013Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart03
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0773_1839 :
    rowColumnCheck integerGrams directData pair0773 1839 = true :=
  row_decoded_column integerGrams directData pair0773 pair1839 1839 pair_query1839.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0773 pair1839 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0773 pair1839 12 47 37 63 0 0 0 0 0 pair_query0773.permutations pair_query1839.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0773 pair1839 773 1839 81 2 1 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0773 pair_query1839 holo_map081 holo_dim2 holo_nums2 entry_holo2_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    37 63 47 65 2 1 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0841 ordered_query4268 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 63 37 47 16 1 6 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0867 ordered_query2526 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0270 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 37 63 12 16 1 20 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3186 ordered_query4233
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0816 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 63 37 12 65 2 20 10 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3212 ordered_query2491 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0570 (by decide +kernel) )) scalar065_10)

theorem coefficient_0773_1948 :
    rowColumnCheck integerGrams directData pair0773 1948 = true :=
  row_decoded_column integerGrams directData pair0773 pair1948 1948 pair_query1948.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0773 pair1948 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0773
    pair1948 12 47 41 62 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query0773.permutations pair_query1948.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0773 pair1948 773 1948 81 2 1 13 14 1 1 (-48757056057902854962638029692) (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query0773 pair_query1948 holo_map081
    holo_dim2 holo_nums2 entry_holo2_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 41 62 47 69 2 9 25 28 (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query0845 ordered_query4201 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0277 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 62 41 47 20 2 9 25 28 1
    (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0866 ordered_query2794 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0277 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 41 62 12 20 2 20 18 28 (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query3190
    ordered_query4166 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0578 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 62 41 12 69 2 20 18
    28 1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query3211 ordered_query2759 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0578
    (by decide +kernel) )) scalar056_00)

theorem coefficient_0773_1972 :
    rowColumnCheck integerGrams directData pair0773 1972 = true :=
  row_decoded_column integerGrams directData pair0773 pair1972 1972 pair_query1972.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0773 pair1972 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0773 pair1972 12 47 42 61 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query0773.permutations
    pair_query1972.permutations (row_hnum_of_cached_queries integerGrams directData pair0773 pair1972 773 1972 81 2 1 12 14 1 1 48757056057902854962638029692 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query0773
    pair_query1972 holo_map081 holo_dim2 holo_nums2 entry_holo2_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 42 61 47 5 2 9 25 28 1 1 (-36054716399599463140659507423) (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query0846 ordered_query4134 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0277 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    61 42 47 84 2 9 25 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0865 ordered_query2861 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0277 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 42 61 12 84 2 20 18 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query3191 ordered_query4099 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0578 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 47 61 42 12 5 2 20 18 28 1 1 (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query3210 ordered_query2826 mixed_map005 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0578 (by decide +kernel) )) scalar056_12)

theorem coefficient_0773_1992 :
    rowColumnCheck integerGrams directData pair0773 1992 = true :=
  row_decoded_column integerGrams directData pair0773 pair1992 1992 pair_query1992.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0773 pair1992 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0773 pair1992 12 47 43 57 0 0 0 0 0 pair_query0773.permutations pair_query1992.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0773 pair1992 773 1992 81 2 1 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0773 pair_query1992 holo_map081 holo_dim2 holo_nums2 entry_holo2_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    43 57 47 1 1 6 30 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0847 ordered_query3866 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0270 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 57 43 47 80 2 1 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0861 ordered_query2928 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 43 57 12 80 2 20 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3192 ordered_query3831
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0570 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 57 43 12 1 1 20 16 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3206 ordered_query2893 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0816 (by decide +kernel) )) scalar065_10)

theorem coefficient_0774_0119 :
    rowColumnCheck integerGrams directData pair0774 119 = true :=
  row_decoded_column integerGrams directData pair0774 pair0119 119 pair_query0119.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0774 pair0119 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0774
    pair0119 12 48 1 53 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0774.permutations pair_query0119.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0774 pair0119 774 119 89 3 1 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0774 pair_query0119 holo_map089
    holo_dim3 holo_nums3 entry_holo3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 1 53 48 72 2 10 15 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0805 ordered_query3599 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 53 1 48 17 1 6 1 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0857 ordered_query0115 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 1 53 12 17 1 11 16 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3217
    ordered_query3563 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0456 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 53 1 12 72 2 6 1 28 1
    1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3269 ordered_query0079 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0169
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0774_0372 :
    rowColumnCheck integerGrams directData pair0774 372 = true :=
  row_decoded_column integerGrams directData pair0774 pair0372 372 pair_query0372.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0774 pair0372 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0774 pair0372 12 48 5 52 0 0 0 0 0 pair_query0774.permutations pair_query0372.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0774 pair0372 774 372 89 3 1 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0774 pair_query0372 holo_map089 holo_dim3 holo_nums3 entry_holo3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 5
    52 48 76 2 24 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0809 ordered_query3532 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0687 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 52 5 48 21 2 9 2 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0856 ordered_query0383 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0254 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 5 52 12 21 2 11 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3221 ordered_query3496 mixed_map021 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0326 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 52 5 12 76 2 6 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3268 ordered_query0347 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0189 (by decide +kernel) )) scalar065_10)

theorem coefficient_0774_0609 :
    rowColumnCheck integerGrams directData pair0774 609 = true :=
  row_decoded_column integerGrams directData pair0774 pair0609 609 pair_query0609.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0774 pair0609 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0774 pair0609 12 48 9 51 0 0 0 0 0 pair_query0774.permutations pair_query0609.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0774 pair0609 774 609 89 3 1 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0774 pair_query0609 holo_map089 holo_dim3 holo_nums3 entry_holo3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 9
    51 48 12 2 24 15 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0813 ordered_query3465 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0687 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 51 9 48 85 2 9 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0855 ordered_query0651 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0254 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 9 51 12 85 2 11 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3225 ordered_query3429 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0326 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 51 9 12 12 2 6 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3267 ordered_query0615 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0189 (by decide +kernel) )) scalar065_10)

theorem coefficient_0774_0774 :
    rowColumnCheck integerGrams directData pair0774 774 = true :=
  row_decoded_column integerGrams directData pair0774 pair0774 774 pair_query0774.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0774 pair0774 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0774 pair0774 12 48 12 48 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0774.permutations
    pair_query0774.permutations (row_hnum_of_cached_queries integerGrams directData pair0774 pair0774 774 774 89 3 1 1 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0774
    pair_query0774 holo_map089 holo_dim3 holo_nums3 entry_holo3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 12 48 48 0 0 12 48 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0816 ordered_query3264 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0852 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 12 48 12 48 89 3 1 1 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0852 ordered_query0852 mixed_map089 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 12 48 12 89 3 8 8 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query3228 ordered_query3228 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48
    48 12 12 0 0 48 12 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3264 ordered_query0816 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3228 (by decide +kernel) )) scalar030_06)

theorem coefficient_0774_0827 :
    rowColumnCheck integerGrams directData pair0774 827 = true :=
  row_decoded_column integerGrams directData pair0774 pair0827 827 pair_query0827.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0774 pair0827 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0774
    pair0827 12 48 13 47 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0774.permutations pair_query0827.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0774 pair0827 774 827 89 3 1 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0774 pair_query0827 holo_map089
    holo_dim3 holo_nums3 entry_holo3_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 13 47 48 8 1 3 8 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0817 ordered_query3197 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 47 13 48 81 2 1 2 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0851 ordered_query0919 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0030 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 48 13 47 12 81 2 11 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3229 ordered_query3161 mixed_map081
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 47 13 12 8 1 18 13 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3263 ordered_query0883 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0733 (by decide +kernel) )) scalar030_03)

theorem coefficient_0774_0883 :
    rowColumnCheck integerGrams directData pair0774 883 = true :=
  row_decoded_column integerGrams directData pair0774 pair0883 883 pair_query0883.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0774 pair0883 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0774 pair0883 12 48 14 50 0 0 0 0 0 pair_query0774.permutations pair_query0883.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0774 pair0883 774 883 89 3 1 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0774 pair_query0883 holo_map089 holo_dim3 holo_nums3 entry_holo3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 14 50
    48 136 1 3 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0818 ordered_query3398 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0158 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 50 14 48 209 3 1 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0854 ordered_query0986 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 14 50 12 209 3 10 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3230 ordered_query3362 mixed_map209 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 50 14 12 136 1 28 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3266 ordered_query0950
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1133 (by decide +kernel) )) scalar065_10)

theorem coefficient_0774_0934 :
    rowColumnCheck integerGrams directData pair0774 934 = true :=
  row_decoded_column integerGrams directData pair0774 pair0934 934 pair_query0934.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0774 pair0934 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0774 pair0934 12 48 15 49 0 0 0 0 0 pair_query0774.permutations pair_query0934.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0774 pair0934 774 934 89 3 1 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0774 pair_query0934 holo_map089 holo_dim3 holo_nums3 entry_holo3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 15 49
    48 128 1 3 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0819 ordered_query3331 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0148 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 49 15 48 217 3 1 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0853 ordered_query1053 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 15 49 12 217 3 9 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3231 ordered_query3295 mixed_map217 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 49 15 12 128 1 38 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3265 ordered_query1017
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1533 (by decide +kernel) )) scalar065_10)

theorem coefficient_0774_1868 :
    rowColumnCheck integerGrams directData pair0774 1868 = true :=
  row_decoded_column integerGrams directData pair0774 pair1868 1868 pair_query1868.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0774 pair1868 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0774 pair1868 12 48 38 63 0 0 0 0 0 pair_query0774.permutations pair_query1868.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0774 pair1868 774 1868 89 3 1 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0774 pair_query1868 holo_map089 holo_dim3 holo_nums3 entry_holo3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    38 63 48 73 3 1 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0842 ordered_query4269 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0035 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 63 38 48 16 1 6 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0867 ordered_query2594 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0271 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 38 63 12 16 1 21 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3254 ordered_query4233
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0856 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 63 38 12 73 3 14 8 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3279 ordered_query2558 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0260 (by decide +kernel) )) scalar065_10)

theorem coefficient_0774_1993 :
    rowColumnCheck integerGrams directData pair0774 1993 = true :=
  row_decoded_column integerGrams directData pair0774 pair1993 1993 pair_query1993.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0774 pair1993 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0774 pair1993 12 48 43 58 0 0 0 0 0 pair_query0774.permutations pair_query1993.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0774 pair1993 774 1993 89 3 1 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0774 pair_query1993 holo_map089 holo_dim3 holo_nums3 entry_holo3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    43 58 48 1 1 6 31 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0847 ordered_query3934 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0271 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 58 43 48 88 3 1 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0862 ordered_query2929 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 43 58 12 88 3 14 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3259 ordered_query3898 mixed_map088 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0260 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 58 43 12 1 1 21 16 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3274 ordered_query2893
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0856 (by decide +kernel) )) scalar065_10)

theorem coefficient_0775_0184 :
    rowColumnCheck integerGrams directData pair0775 184 = true :=
  row_decoded_column integerGrams directData pair0775 pair0184 184 pair_query0184.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0775 pair0184 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0775
    pair0184 12 49 2 53 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0775.permutations pair_query0184.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0775 pair0184 775 184 217 3 1 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0775 pair_query0184 holo_map217
    holo_dim3 holo_nums3 entry_holo3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 2 53 49 200 2 10 15 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0806 ordered_query3600 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 53 2 49 17 1 6 2 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0857 ordered_query0183 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 2 53 12 17 1 12 16 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3285
    ordered_query3563 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0496 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 53 2 12 200 2 6 1 28
    1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3336 ordered_query0146 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0169
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0775_0433 :
    rowColumnCheck integerGrams directData pair0775 433 = true :=
  row_decoded_column integerGrams directData pair0775 pair0433 433 pair_query0433.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0775 pair0433 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0775 pair0433 12 49 6 52 0 0 0 0 0 pair_query0775.permutations pair_query0433.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0775 pair0433 775 433 217 3 1 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0775 pair_query0433 holo_map217 holo_dim3 holo_nums3 entry_holo3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 6
    52 49 204 2 24 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0810 ordered_query3533 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0687 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 52 6 49 21 2 9 3 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0856 ordered_query0451 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0255 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 6 52 12 21 2 12 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3289 ordered_query3496 mixed_map021 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0354 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 52 6 12 204 2 6 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3335 ordered_query0414 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0189 (by decide +kernel) )) scalar065_10)

theorem coefficient_0775_0666 :
    rowColumnCheck integerGrams directData pair0775 666 = true :=
  row_decoded_column integerGrams directData pair0775 pair0666 666 pair_query0666.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0775 pair0666 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0775 pair0666 12 49 10 51 0 0 0 0 0 pair_query0775.permutations pair_query0666.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0775 pair0666 775 666 217 3 1 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0775 pair_query0666 holo_map217 holo_dim3 holo_nums3 entry_holo3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    10 51 49 140 2 24 15 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0814 ordered_query3466 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0687 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 51 10 49 85 2 9 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0855 ordered_query0719 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0255 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 10 51 12 85 2 12 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3293 ordered_query3429 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0354 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 51 10 12 140 2 6 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3334 ordered_query0682 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0189 (by decide +kernel) )) scalar065_10)

theorem coefficient_0775_0775 :
    rowColumnCheck integerGrams directData pair0775 775 = true :=
  row_decoded_column integerGrams directData pair0775 pair0775 775 pair_query0775.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0775 pair0775 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0775 pair0775 12 49 12 49 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0775.permutations
    pair_query0775.permutations (row_hnum_of_cached_queries integerGrams directData pair0775 pair0775 775 775 217 3 1 1 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0775
    pair_query0775 holo_map217 holo_dim3 holo_nums3 entry_holo3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 12 49 49 0 0 12 49 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0816 ordered_query3332 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0853 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 12 49 12 49 217 3 1 1 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0853 ordered_query0853 mixed_map217 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 12 49 12 217 3 8 8 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query3295 ordered_query3295 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49
    49 12 12 0 0 49 12 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3332 ordered_query0816 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3295 (by decide +kernel) )) scalar030_06)

theorem coefficient_0775_0830 :
    rowColumnCheck integerGrams directData pair0775 830 = true :=
  row_decoded_column integerGrams directData pair0775 pair0830 830 pair_query0830.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0775 pair0830 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0775 pair0830 12 49 13 50 0 0 0 0 0 pair_query0775.permutations pair_query0830.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0775 pair0830 775 830 217 3 1 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0775 pair_query0830 holo_map217 holo_dim3 holo_nums3 entry_holo3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    13 50 49 8 1 3 38 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0817 ordered_query3399 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0158 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 50 13 49 209 3 1 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0854 ordered_query0920 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 13 50 12 209 3 9 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3296 ordered_query3362 mixed_map209 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 50 13 12 8 1 28 13 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3333 ordered_query0883 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1133 (by decide +kernel) )) scalar065_10)

theorem coefficient_0775_0880 :
    rowColumnCheck integerGrams directData pair0775 880 = true :=
  row_decoded_column integerGrams directData pair0775 pair0880 880 pair_query0880.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0775 pair0880 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0775
    pair0880 12 49 14 47 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0775.permutations pair_query0880.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0775 pair0880 775 880 217 3 1 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0775 pair_query0880 holo_map217
    holo_dim3 holo_nums3 entry_holo3_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 14 47 49 136 1 3 8 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0818 ordered_query3198 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 47 14 49 81 2 1 3 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0851 ordered_query0987 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0031 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 49 14 47 12 81 2 12 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3297 ordered_query3161 mixed_map081
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0346 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 47 14 12 136 1 18 13 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3330 ordered_query0950 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0733 (by decide +kernel) )) scalar030_03)

theorem coefficient_0775_0933 :
    rowColumnCheck integerGrams directData pair0775 933 = true :=
  row_decoded_column integerGrams directData pair0775 pair0933 933 pair_query0933.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0775 pair0933 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0775 pair0933 12 49 15 48 0 0 0 0 0 pair_query0775.permutations pair_query0933.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0775 pair0933 775 933 217 3 1 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0775 pair_query0933 holo_map217 holo_dim3 holo_nums3 entry_holo3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    15 48 49 128 1 3 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0819 ordered_query3265 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0158 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 48 15 49 89 3 1 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0852 ordered_query1054 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 15 48 12 89 3 9 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3298 ordered_query3228 mixed_map089 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 48 15 12 128 1 28 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3331 ordered_query1017
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1133 (by decide +kernel) )) scalar065_10)

theorem coefficient_0775_1896 :
    rowColumnCheck integerGrams directData pair0775 1896 = true :=
  row_decoded_column integerGrams directData pair0775 pair1896 1896 pair_query1896.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0775 pair1896 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0775 pair1896 12 49 39 63 0 0 0 0 0 pair_query0775.permutations pair_query1896.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0775 pair1896 775 1896 217 3 1 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0775 pair_query1896 holo_map217 holo_dim3 holo_nums3 entry_holo3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    39 63 49 201 3 1 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0843 ordered_query4270 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0035 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 63 39 49 16 1 6 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0867 ordered_query2662 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 39 63 12 16 1 22 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3322 ordered_query4233
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0896 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 63 39 12 201 3 14 8 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3346 ordered_query2625 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0260 (by decide +kernel) )) scalar065_10)

theorem coefficient_0775_1994 :
    rowColumnCheck integerGrams directData pair0775 1994 = true :=
  row_decoded_column integerGrams directData pair0775 pair1994 1994 pair_query1994.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0775 pair1994 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0775 pair1994 12 49 43 59 0 0 0 0 0 pair_query0775.permutations pair_query1994.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0775 pair1994 775 1994 217 3 1 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0775 pair_query1994 holo_map217 holo_dim3 holo_nums3 entry_holo3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    43 59 49 1 1 6 32 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0847 ordered_query4002 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0272 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 59 43 49 216 3 1 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0863 ordered_query2930 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 43 59 12 216 3 14 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3326 ordered_query3965 mixed_map216 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0260 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 59 43 12 1 1 22 16 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3342 ordered_query2893
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0896 (by decide +kernel) )) scalar065_10)

theorem coefficient_0776_0248 :
    rowColumnCheck integerGrams directData pair0776 248 = true :=
  row_decoded_column integerGrams directData pair0776 pair0248 248 pair_query0248.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0776 pair0248 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0776
    pair0248 12 50 3 53 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0776.permutations pair_query0248.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0776 pair0248 776 248 209 3 1 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0776 pair_query0248 holo_map209
    holo_dim3 holo_nums3 entry_holo3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 3 53 50 192 2 10 15 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0807 ordered_query3601 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 53 3 50 17 1 6 3 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0857 ordered_query0251 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0243 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 3 53 12 17 1 13 16 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3353
    ordered_query3563 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0536 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 53 3 12 192 2 6 1 28
    1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3403 ordered_query0213 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0169
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0776_0493 :
    rowColumnCheck integerGrams directData pair0776 493 = true :=
  row_decoded_column integerGrams directData pair0776 pair0493 493 pair_query0493.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0776 pair0493 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0776 pair0493 12 50 7 52 0 0 0 0 0 pair_query0776.permutations pair_query0493.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0776 pair0493 776 493 209 3 1 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0776 pair_query0493 holo_map209 holo_dim3 holo_nums3 entry_holo3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 7
    52 50 196 2 24 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0811 ordered_query3534 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0687 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 52 7 50 21 2 9 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0856 ordered_query0519 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0256 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 7 52 12 21 2 13 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3357 ordered_query3496 mixed_map021 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0382 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 52 7 12 196 2 6 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3402 ordered_query0481 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0189 (by decide +kernel) )) scalar065_10)

theorem coefficient_0776_0722 :
    rowColumnCheck integerGrams directData pair0776 722 = true :=
  row_decoded_column integerGrams directData pair0776 pair0722 722 pair_query0722.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0776 pair0722 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0776 pair0722 12 50 11 51 0 0 0 0 0 pair_query0776.permutations pair_query0722.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0776 pair0722 776 722 209 3 1 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0776 pair_query0722 holo_map209 holo_dim3 holo_nums3 entry_holo3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    11 51 50 132 2 24 15 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0815 ordered_query3467 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0687 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 51 11 50 85 2 9 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0855 ordered_query0787 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0256 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 11 51 12 85 2 13 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3361 ordered_query3429 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0382 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 51 11 12 132 2 6 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3401 ordered_query0749 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0189 (by decide +kernel) )) scalar065_10)

theorem coefficient_0776_0776 :
    rowColumnCheck integerGrams directData pair0776 776 = true :=
  row_decoded_column integerGrams directData pair0776 pair0776 776 pair_query0776.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0776 pair0776 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0776 pair0776 12 50 12 50 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0776.permutations
    pair_query0776.permutations (row_hnum_of_cached_queries integerGrams directData pair0776 pair0776 776 776 209 3 1 1 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0776
    pair_query0776 holo_map209 holo_dim3 holo_nums3 entry_holo3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 12 50 50 0 0 12 50 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0816 ordered_query3400 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0854 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 12 50 12 50 209 3 1 1 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0854 ordered_query0854 mixed_map209 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 12 50 12 209 3 8 8 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query3362 ordered_query3362 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50
    50 12 12 0 0 50 12 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3400 ordered_query0816 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3362 (by decide +kernel) )) scalar030_06)

theorem coefficient_0776_0829 :
    rowColumnCheck integerGrams directData pair0776 829 = true :=
  row_decoded_column integerGrams directData pair0776 pair0829 829 pair_query0829.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0776 pair0829 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0776 pair0829 12 50 13 49 0 0 0 0 0 pair_query0776.permutations pair_query0829.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0776 pair0829 776 829 209 3 1 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0776 pair_query0829 holo_map209 holo_dim3 holo_nums3 entry_holo3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    13 49 50 8 1 3 28 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0817 ordered_query3333 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0148 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 49 13 50 217 3 1 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0853 ordered_query0921 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 13 49 12 217 3 10 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3363 ordered_query3295 mixed_map217 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 49 13 12 8 1 38 13 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3399 ordered_query0883 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1533 (by decide +kernel) )) scalar065_10)

theorem coefficient_0776_0881 :
    rowColumnCheck integerGrams directData pair0776 881 = true :=
  row_decoded_column integerGrams directData pair0776 pair0881 881 pair_query0881.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0776 pair0881 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0776 pair0881 12 50 14 48 0 0 0 0 0 pair_query0776.permutations pair_query0881.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0776 pair0881 776 881 209 3 1 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0776 pair_query0881 holo_map209 holo_dim3 holo_nums3 entry_holo3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    14 48 50 136 1 3 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0818 ordered_query3266 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0148 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 48 14 50 89 3 1 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0852 ordered_query0988 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 14 48 12 89 3 10 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3364 ordered_query3228 mixed_map089 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 48 14 12 136 1 38 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3398 ordered_query0950
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1533 (by decide +kernel) )) scalar065_10)

theorem coefficient_0776_0932 :
    rowColumnCheck integerGrams directData pair0776 932 = true :=
  row_decoded_column integerGrams directData pair0776 pair0932 932 pair_query0932.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0776 pair0932 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0776
    pair0932 12 50 15 47 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0776.permutations pair_query0932.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0776 pair0932 776 932 209 3 1 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0776 pair_query0932 holo_map209
    holo_dim3 holo_nums3 entry_holo3_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 15 47 50 128 1 3 8 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0819 ordered_query3199 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 47 15 50 81 2 1 4 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0851 ordered_query1055 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0032 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 50 15 47 12 81 2 13 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3365 ordered_query3161 mixed_map081
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0374 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 47 15 12 128 1 18 13 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3397 ordered_query1017 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0733 (by decide +kernel) )) scalar030_03)

theorem coefficient_0776_1923 :
    rowColumnCheck integerGrams directData pair0776 1923 = true :=
  row_decoded_column integerGrams directData pair0776 pair1923 1923 pair_query1923.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0776 pair1923 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0776 pair1923 12 50 40 63 0 0 0 0 0 pair_query0776.permutations pair_query1923.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0776 pair1923 776 1923 209 3 1 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0776 pair_query1923 holo_map209 holo_dim3 holo_nums3 entry_holo3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    40 63 50 193 3 1 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0844 ordered_query4271 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0035 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 63 40 50 16 1 6 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0867 ordered_query2730 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0273 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 40 63 12 16 1 23 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3390 ordered_query4233
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0936 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 63 40 12 193 3 14 8 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3413 ordered_query2692 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0260 (by decide +kernel) )) scalar065_10)

theorem coefficient_0776_1995 :
    rowColumnCheck integerGrams directData pair0776 1995 = true :=
  row_decoded_column integerGrams directData pair0776 pair1995 1995 pair_query1995.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0776 pair1995 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0776 pair1995 12 50 43 60 0 0 0 0 0 pair_query0776.permutations pair_query1995.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0776 pair1995 776 1995 209 3 1 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0776 pair_query1995 holo_map209 holo_dim3 holo_nums3 entry_holo3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    43 60 50 1 1 6 33 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0847 ordered_query4070 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0273 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 60 43 50 208 3 1 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0864 ordered_query2931 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 43 60 12 208 3 14 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3393 ordered_query4032 mixed_map208 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0260 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 60 43 12 1 1 23 16 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3410 ordered_query2893
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0936 (by decide +kernel) )) scalar065_10)

theorem coefficient_0777_0052 :
    rowColumnCheck integerGrams directData pair0777 52 = true :=
  row_decoded_column integerGrams directData pair0777 pair0052 52 pair_query0052.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0777 pair0052 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0777 pair0052 12 51 0 52 0 0 0 0 0 pair_query0777.permutations pair_query0052.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0777 pair0052 777 52 85 2 9 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0777 pair_query0052 holo_map085 holo_dim2 holo_nums2 entry_holo2_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 0
    52 51 64 1 10 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0804 ordered_query3535 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0428 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 52 0 51 21 2 9 0 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0856 ordered_query0051 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0252 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 0 52 12 21 2 17 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3417 ordered_query3496 mixed_map021 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0494 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 52 0 12 64 1 38 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3469 ordered_query0012 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1520 (by decide +kernel) )) scalar065_10)

theorem coefficient_0777_0311 :
    rowColumnCheck integerGrams directData pair0777 311 = true :=
  row_decoded_column integerGrams directData pair0777 pair0311 311 pair_query0311.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0777 pair0311 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0777 pair0311 12 51 4 53 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0777.permutations
    pair_query0311.permutations (row_hnum_of_cached_queries integerGrams directData pair0777 pair0311 777 311 85 2 9 8 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query0777 pair_query0311 holo_map085 holo_dim2 holo_nums2 entry_holo2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 4 53 51 68 1 30 38 40 (-1) (-1) (-12648297200492626168200029325)
    (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0808 ordered_query3602 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1238 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 53 4 51 17 1 6 4 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0857 ordered_query0319 First066Data.first066_mixed_map017
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 4 53 12 17 1 14 16 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query3421 ordered_query3563 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0576 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 53 4 12 68 1 28 20 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query3470 ordered_query0280 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1140 (by decide +kernel) )) scalar030_02)

theorem coefficient_0777_0547 :
    rowColumnCheck integerGrams directData pair0777 547 = true :=
  row_decoded_column integerGrams directData pair0777 pair0547 547 pair_query0547.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0777 pair0547 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0777 pair0547 12 51 8 47 0 0 0 0 0 pair_query0777.permutations pair_query0547.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0777 pair0547 777 547 85 2 9 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0777 pair_query0547 holo_map085 holo_dim2 holo_nums2 entry_holo2_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 8
    47 51 4 1 30 8 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0812 ordered_query3200 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1208 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 12 47 8 51 81 2 1 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0851 ordered_query0587 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0036
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 8 47 12 81 2 19 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3425 ordered_query3161 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0542 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 47 8 12 4 1 18 20 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3464 ordered_query0548 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0740 (by decide +kernel) )) scalar065_10)

theorem coefficient_0777_0606 :
    rowColumnCheck integerGrams directData pair0777 606 = true :=
  row_decoded_column integerGrams directData pair0777 pair0606 606 pair_query0606.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0777 pair0606 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0777 pair0606 12 51 9 48 0 0 0 0 0 pair_query0777.permutations pair_query0606.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0777 pair0606 777 606 85 2 9 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0777 pair_query0606 holo_map085 holo_dim2 holo_nums2 entry_holo2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 9
    48 51 12 2 24 6 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0813 ordered_query3267 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0678 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 12 48 9 51 89 3 1 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0852 ordered_query0654 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0023
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 9 48 12 89 3 13 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3426 ordered_query3228 mixed_map089 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 48 9 12 12 2 15 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3465 ordered_query0615 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0441 (by decide +kernel) )) scalar065_10)

theorem coefficient_0777_0664 :
    rowColumnCheck integerGrams directData pair0777 664 = true :=
  row_decoded_column integerGrams directData pair0777 pair0664 664 pair_query0664.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0777 pair0664 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0777 pair0664 12 51 10 49 0 0 0 0 0 pair_query0777.permutations pair_query0664.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0777 pair0664 777 664 85 2 9 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0777 pair_query0664 holo_map085 holo_dim2 holo_nums2 entry_holo2_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    10 49 51 140 2 24 6 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0814 ordered_query3334 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0678 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 49 10 51 217 3 1 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0853 ordered_query0721 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 10 49 12 217 3 13 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3427 ordered_query3295 mixed_map217 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 49 10 12 140 2 15 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3466 ordered_query0682 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0441 (by decide +kernel) )) scalar065_10)

theorem coefficient_0777_0721 :
    rowColumnCheck integerGrams directData pair0777 721 = true :=
  row_decoded_column integerGrams directData pair0777 pair0721 721 pair_query0721.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0777 pair0721 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0777 pair0721 12 51 11 50 0 0 0 0 0 pair_query0777.permutations pair_query0721.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0777 pair0721 777 721 85 2 9 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0777 pair_query0721 holo_map085 holo_dim2 holo_nums2 entry_holo2_0130 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    11 50 51 132 2 24 6 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0815 ordered_query3401 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0678 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 50 11 51 209 3 1 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0854 ordered_query0788 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 11 50 12 209 3 13 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3428 ordered_query3362 mixed_map209 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 50 11 12 132 2 15 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3467 ordered_query0749 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0441 (by decide +kernel) )) scalar065_10)

theorem coefficient_0777_0777 :
    rowColumnCheck integerGrams directData pair0777 777 = true :=
  row_decoded_column integerGrams directData pair0777 pair0777 777 pair_query0777.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0777 pair0777 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0777 pair0777 12 51 12 51 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0777.permutations
    pair_query0777.permutations (row_hnum_of_cached_queries integerGrams directData pair0777 pair0777 777 777 85 2 9 9 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0777
    pair_query0777 holo_map085 holo_dim2 holo_nums2 entry_holo2_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 12 51 51 0 0 12 51 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0816 ordered_query3468 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0855 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 12 51 12 51 85 2 9 9 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0855 ordered_query0855 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0261 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 12 51 12 85 2 18 18 28 (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query3429 ordered_query3429 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0522 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    51 12 12 0 0 51 12 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query3468 ordered_query0816 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3429 (by decide +kernel) )) scalar047_03)

theorem coefficient_0777_1230 :
    rowColumnCheck integerGrams directData pair0777 1230 = true :=
  row_decoded_column integerGrams directData pair0777 pair1230 1230 pair_query1230.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0777 pair1230 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0777 pair1230 12 51 21 54 0 0 0 0 0 pair_query0777.permutations pair_query1230.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0777 pair1230 777 1230 85 2 9 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0777 pair_query1230 holo_map085 holo_dim2 holo_nums2 entry_holo2_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    21 54 51 6 2 9 15 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0825 ordered_query3669 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0267 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 54 21 51 83 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0858 ordered_query1458 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 21 54 12 83 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3438 ordered_query3630 mixed_map083 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 54 21 12 6 2 6 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3471 ordered_query1419 mixed_map006
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0186 (by decide +kernel) )) scalar065_10)

theorem coefficient_0777_1525 :
    rowColumnCheck integerGrams directData pair0777 1525 = true :=
  row_decoded_column integerGrams directData pair0777 pair1525 1525 pair_query1525.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0777 pair1525 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0777 pair1525 12 51 28 55 0 0 0 0 0 pair_query0777.permutations pair_query1525.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0777 pair1525 777 1525 85 2 9 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0777 pair_query1525 holo_map085 holo_dim2 holo_nums2 entry_holo2_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    28 55 51 38 2 9 15 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0832 ordered_query3736 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0267 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 55 28 51 115 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0859 ordered_query1927 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 28 55 12 115 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3445 ordered_query3697 mixed_map115
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 55 28 12 38 2 6 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3472
    ordered_query1888 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0186 (by decide +kernel) )) scalar065_10)

theorem coefficient_0777_1771 :
    rowColumnCheck integerGrams directData pair0777 1771 = true :=
  row_decoded_column integerGrams directData pair0777 pair1771 1771 pair_query1771.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0777 pair1771 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0777 pair1771 12 51 35 56 0 0 0 0 0 pair_query0777.permutations pair_query1771.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0777 pair1771 777 1771 85 2 9 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0777 pair_query1771 holo_map085 holo_dim2 holo_nums2 entry_holo2_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    35 56 51 36 2 9 15 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0839 ordered_query3803 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0267 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 56 35 51 113 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0860 ordered_query2396 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 35 56 12 113 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3452 ordered_query3764
    First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 56 35 12 36 2 6 18 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3473 ordered_query2357 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0186 (by decide +kernel) )) scalar065_10)

theorem coefficient_0777_1838 :
    rowColumnCheck integerGrams directData pair0777 1838 = true :=
  row_decoded_column integerGrams directData pair0777 pair1838 1838 pair_query1838.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0777 pair1838 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0777 pair1838 12 51 37 62 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query0777.permutations
    pair_query1838.permutations (row_hnum_of_cached_queries integerGrams directData pair0777 pair1838 777 1838 85 2 9 10 14 (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0777
    pair_query1838 holo_map085 holo_dim2 holo_nums2 entry_holo2_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 37 62 51 65 2 1 26 28 1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query0841 ordered_query4205 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    62 37 51 20 2 9 24 28 1 (-1) 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0866 ordered_query2530 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0276 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 37 62 12 20 2 21 18 28 (-1) 1 34242231940427512342629963675 (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query3454 ordered_query4166 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0606 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 51 62 37 12 65 2 23 10 28 (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query3479 ordered_query2491 mixed_map065 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0654 (by decide +kernel) )) scalar047_00)

theorem coefficient_0777_1949 :
    rowColumnCheck integerGrams directData pair0777 1949 = true :=
  row_decoded_column integerGrams directData pair0777 pair1949 1949 pair_query1949.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0777 pair1949 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0777 pair1949 12 51 41 63 0 0 0 0 0 pair_query0777.permutations pair_query1949.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0777 pair1949 777 1949 85 2 9 12 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0777 pair_query1949 holo_map085 holo_dim2 holo_nums2 entry_holo2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    41 63 51 69 2 9 27 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0845 ordered_query4272 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0279 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 63 41 51 16 1 6 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0867 ordered_query2798 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0274 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 41 63 12 16 1 24 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3458 ordered_query4233
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0976 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 63 41 12 69 2 22 18 28 (-1) (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3480 ordered_query2759 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0634 (by decide +kernel) )) scalar065_10)

theorem coefficient_0777_1968 :
    rowColumnCheck integerGrams directData pair0777 1968 = true :=
  row_decoded_column integerGrams directData pair0777 pair1968 1968 pair_query1968.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0777 pair1968 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0777
    pair1968 12 51 42 57 (-181455657647865285794310501300) 34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675 pair_query0777.permutations pair_query1968.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0777 pair1968 777 1968 85 2 9 11 14 (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0777 pair_query1968
    holo_map085 holo_dim2 holo_nums2 entry_holo2_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 42 57 51 5 2 9 24 28 1 1 34243527198477718498674462165 34243527198477718498674462165
    IntegerQuarticData.mixed2 ordered_query0846 ordered_query3870 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0276 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    57 42 51 80 2 1 26 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0861 ordered_query2865 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 42 57 12 80 2 23 10 28 1 1 8754044484232528676503037730 8754044484232528676503037730
    IntegerQuarticData.mixed2 ordered_query3459 ordered_query3831 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0654 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 51 57 42 12 5 2 21 18 28 1 1 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query3474 ordered_query2826 mixed_map005 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0606 (by decide +kernel) )) scalar030_01)

theorem coefficient_0777_1996 :
    rowColumnCheck integerGrams directData pair0777 1996 = true :=
  row_decoded_column integerGrams directData pair0777 pair1996 1996 pair_query1996.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0777 pair1996 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0777 pair1996 12 51 43 61 0 0 0 0 0 pair_query0777.permutations pair_query1996.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0777 pair1996 777 1996 85 2 9 13 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0777 pair_query1996 holo_map085 holo_dim2 holo_nums2 entry_holo2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    43 61 51 1 1 6 34 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0847 ordered_query4138 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0274 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 61 43 51 84 2 9 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0865 ordered_query2932 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0279 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 43 61 12 84 2 22 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3460 ordered_query4099
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0634 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 61 43 12 1 1 24 16 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3478 ordered_query2893 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0976 (by decide +kernel) )) scalar065_10)

theorem coefficient_0778_0051 :
    rowColumnCheck integerGrams directData pair0778 51 = true :=
  row_decoded_column integerGrams directData pair0778 pair0051 51 pair_query0051.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0778 pair0051 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0778 pair0051 12 52 0 51 0 0 0 0 0 pair_query0778.permutations pair_query0051.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0778 pair0051 778 51 21 2 9 0 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0778 pair_query0051 holo_map021 holo_dim2 holo_nums2 entry_holo2_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 0 51
    52 64 1 10 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0804 ordered_query3469 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0438 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 51 0 52 85 2 9 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0855 ordered_query0052 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0252 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 0 51 12 85 2 17 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3484 ordered_query3429 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0494 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 51 0 12 64 1 28 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3535 ordered_query0012 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1120 (by decide +kernel) )) scalar065_10)

theorem coefficient_0778_0305 :
    rowColumnCheck integerGrams directData pair0778 305 = true :=
  row_decoded_column integerGrams directData pair0778 pair0305 305 pair_query0305.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0778 pair0305 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0778 pair0305 12 52 4 47 0 0 0 0 0 pair_query0778.permutations pair_query0305.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0778 pair0305 778 305 21 2 9 1 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0778 pair_query0305 holo_map021 holo_dim2 holo_nums2 entry_holo2_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 4 47
    52 68 1 30 8 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0808 ordered_query3201 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1208 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 12 47 4 52 81 2 1 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0851 ordered_query0320 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0037
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 4 47 12 81 2 18 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3488 ordered_query3161 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0514 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 47 4 12 68 1 18 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3531 ordered_query0280 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0740 (by decide +kernel) )) scalar065_10)

theorem coefficient_0778_0368 :
    rowColumnCheck integerGrams directData pair0778 368 = true :=
  row_decoded_column integerGrams directData pair0778 pair0368 368 pair_query0368.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0778 pair0368 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0778 pair0368 12 52 5 48 0 0 0 0 0 pair_query0778.permutations pair_query0368.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0778 pair0368 778 368 21 2 9 2 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0778 pair_query0368 holo_map021 holo_dim2 holo_nums2 entry_holo2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 5 48
    52 76 2 24 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0809 ordered_query3268 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0678 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 12 48 5 52 89 3 1 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0852 ordered_query0387 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0024
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 5 48 12 89 3 12 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3489 ordered_query3228 mixed_map089 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 48 5 12 76 2 15 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3532 ordered_query0347 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0441 (by decide +kernel) )) scalar065_10)

theorem coefficient_0778_0430 :
    rowColumnCheck integerGrams directData pair0778 430 = true :=
  row_decoded_column integerGrams directData pair0778 pair0430 430 pair_query0430.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0778 pair0430 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0778 pair0430 12 52 6 49 0 0 0 0 0 pair_query0778.permutations pair_query0430.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0778 pair0430 778 430 21 2 9 3 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0778 pair_query0430 holo_map021 holo_dim2 holo_nums2 entry_holo2_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 6 49
    52 204 2 24 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0810 ordered_query3335 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0678 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 49 6 52 217 3 1 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0853 ordered_query0454 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 6 49 12 217 3 12 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3490 ordered_query3295 mixed_map217 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 49 6 12 204 2 15 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3533 ordered_query0414
    mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0441 (by decide +kernel) )) scalar065_10)

theorem coefficient_0778_0491 :
    rowColumnCheck integerGrams directData pair0778 491 = true :=
  row_decoded_column integerGrams directData pair0778 pair0491 491 pair_query0491.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0778 pair0491 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0778 pair0491 12 52 7 50 0 0 0 0 0 pair_query0778.permutations pair_query0491.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0778 pair0491 778 491 21 2 9 4 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0778 pair_query0491 holo_map021 holo_dim2 holo_nums2 entry_holo2_0130 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 7 50
    52 196 2 24 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0811 ordered_query3402 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0678 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 50 7 52 209 3 1 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0854 ordered_query0521 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 7 50 12 209 3 12 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3491 ordered_query3362 mixed_map209 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 50 7 12 196 2 15 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3534 ordered_query0481
    mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0441 (by decide +kernel) )) scalar065_10)

theorem coefficient_0778_0553 :
    rowColumnCheck integerGrams directData pair0778 553 = true :=
  row_decoded_column integerGrams directData pair0778 pair0553 553 pair_query0553.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0778 pair0553 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0778 pair0553 12 52 8 53 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0778.permutations
    pair_query0553.permutations (row_hnum_of_cached_queries integerGrams directData pair0778 pair0553 778 553 21 2 9 8 14 1 1 (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2 pair_query0778
    pair_query0553 holo_map021 holo_dim2 holo_nums2 entry_holo2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 8 53 52 4 1 30 38 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325)
    IntegerQuarticData.mixed1 ordered_query0812 ordered_query3603 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1238 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    53 8 52 17 1 6 5 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0857 ordered_query0588 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 8 53 12 17 1 15 16 40 1 1 56544334180757666293273558335 56544334180757666293273558335
    IntegerQuarticData.mixed1 ordered_query3492 ordered_query3563 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0616 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 52 53 8 12 4 1 28 20 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query3537 ordered_query0548 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1140 (by decide +kernel) )) scalar030_02)

theorem coefficient_0778_0778 :
    rowColumnCheck integerGrams directData pair0778 778 = true :=
  row_decoded_column integerGrams directData pair0778 pair0778 778 pair_query0778.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0778 pair0778 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0778 pair0778 12 52 12 52 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0778.permutations
    pair_query0778.permutations (row_hnum_of_cached_queries integerGrams directData pair0778 pair0778 778 778 21 2 9 9 14 1 1 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0778
    pair_query0778 holo_map021 holo_dim2 holo_nums2 entry_holo2_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 12 52 52 0 0 12 52 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0816 ordered_query3536 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0856 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 12 52 12 52 21 2 9 9 28 1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0856 ordered_query0856 mixed_map021 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0261 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 12 52 12 21 2 18 18 28 1 1 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query3496 ordered_query3496 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0522 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    52 12 12 0 0 52 12 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query3536 ordered_query0816 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3496 (by decide +kernel) )) scalar047_03)

theorem coefficient_0778_1184 :
    rowColumnCheck integerGrams directData pair0778 1184 = true :=
  row_decoded_column integerGrams directData pair0778 pair1184 1184 pair_query1184.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0778 pair1184 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0778 pair1184 12 52 20 54 0 0 0 0 0 pair_query0778.permutations pair_query1184.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0778 pair1184 778 1184 21 2 9 5 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0778 pair_query1184 holo_map021 holo_dim2 holo_nums2 entry_holo2_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 20
    54 52 70 2 9 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0824 ordered_query3670 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0267 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 54 20 52 83 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0858 ordered_query1392 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 20 54 12 83 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3504 ordered_query3630 mixed_map083 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 54 20 12 70 2 6 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3538 ordered_query1352 mixed_map070
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0186 (by decide +kernel) )) scalar065_10)

theorem coefficient_0778_1486 :
    rowColumnCheck integerGrams directData pair0778 1486 = true :=
  row_decoded_column integerGrams directData pair0778 pair1486 1486 pair_query1486.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0778 pair1486 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0778 pair1486 12 52 27 55 0 0 0 0 0 pair_query0778.permutations pair_query1486.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0778 pair1486 778 1486 21 2 9 6 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0778 pair_query1486 holo_map021 holo_dim2 holo_nums2 entry_holo2_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 27
    55 52 102 2 9 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0831 ordered_query3737 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0267 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 55 27 52 115 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0859 ordered_query1861 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 27 55 12 115 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3511 ordered_query3697 mixed_map115 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 55 27 12 102 2 6 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3539 ordered_query1821
    mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0186 (by decide +kernel) )) scalar065_10)

theorem coefficient_0778_1739 :
    rowColumnCheck integerGrams directData pair0778 1739 = true :=
  row_decoded_column integerGrams directData pair0778 pair1739 1739 pair_query1739.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0778 pair1739 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0778 pair1739 12 52 34 56 0 0 0 0 0 pair_query0778.permutations pair_query1739.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0778 pair1739 778 1739 21 2 9 7 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0778 pair_query1739 holo_map021 holo_dim2 holo_nums2 entry_holo2_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 34
    56 52 100 2 9 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0838 ordered_query3804 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0267 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 56 34 52 113 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0860 ordered_query2330 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 34 56 12 113 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3518 ordered_query3764
    First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 56 34 12 100 2 6 18 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3540 ordered_query2290 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0186 (by decide +kernel) )) scalar065_10)

theorem coefficient_0778_1837 :
    rowColumnCheck integerGrams directData pair0778 1837 = true :=
  row_decoded_column integerGrams directData pair0778 pair1837 1837 pair_query1837.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0778 pair1837 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0778
    pair1837 12 52 37 61 (-181455657647865285794310501300) 8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730 pair_query0778.permutations pair_query1837.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0778 pair1837 778 1837 21 2 9 10 14 1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0778 pair_query1837 holo_map021
    holo_dim2 holo_nums2 entry_holo2_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 37 61 52 65 2 1 27 28 1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
    ordered_query0841 ordered_query4139 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 61 37 52 84 2 9 24 28
    (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query0865 ordered_query2531 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0276 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 37 61 12 84 2 21 18 28 (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query3521
    ordered_query4099 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0606 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 61 37 12 65 2 22 10
    28 (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query3545 ordered_query2491 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0626
    (by decide +kernel) )) scalar047_01)

theorem coefficient_0778_1943 :
    rowColumnCheck integerGrams directData pair0778 1943 = true :=
  row_decoded_column integerGrams directData pair0778 pair1943 1943 pair_query1943.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0778 pair1943 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0778 pair1943 12 52 41 57 181455657647865285794310501300 (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675) pair_query0778.permutations
    pair_query1943.permutations (row_hnum_of_cached_queries integerGrams directData pair0778 pair1943 778 1943 21 2 9 11 14 1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0778
    pair_query1943 holo_map021 holo_dim2 holo_nums2 entry_holo2_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 41 57 52 69 2 9 24 28 (-1) 1 34243527198477718498674462165 (-34243527198477718498674462165)
    IntegerQuarticData.mixed2 ordered_query0845 ordered_query3871 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0276 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    57 41 52 80 2 1 27 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0861 ordered_query2799 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 41 57 12 80 2 22 10 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query3525 ordered_query3831 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0626 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 52 57 41 12 69 2 21 18 28 1 (-1) 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2 ordered_query3541 ordered_query2759 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0606 (by decide +kernel) )) scalar030_00)

theorem coefficient_0778_1974 :
    rowColumnCheck integerGrams directData pair0778 1974 = true :=
  row_decoded_column integerGrams directData pair0778 pair1974 1974 pair_query1974.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0778 pair1974 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0778 pair1974 12 52 42 63 0 0 0 0 0 pair_query0778.permutations pair_query1974.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0778 pair1974 778 1974 21 2 9 12 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0778 pair_query1974 holo_map021 holo_dim2 holo_nums2 entry_holo2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    42 63 52 5 2 9 27 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0846 ordered_query4273 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0279 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 63 42 52 16 1 6 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0867 ordered_query2866 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0275 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 42 63 12 16 1 25 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3526 ordered_query4233
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 63 42 12 5 2 22 18 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3547 ordered_query2826 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0634 (by decide +kernel) )) scalar065_10)

theorem coefficient_0778_1997 :
    rowColumnCheck integerGrams directData pair0778 1997 = true :=
  row_decoded_column integerGrams directData pair0778 pair1997 1997 pair_query1997.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0778 pair1997 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0778 pair1997 12 52 43 62 0 0 0 0 0 pair_query0778.permutations pair_query1997.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0778 pair1997 778 1997 21 2 9 13 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0778 pair_query1997 holo_map021 holo_dim2 holo_nums2 entry_holo2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    43 62 52 1 1 6 35 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0847 ordered_query4206 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0275 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 62 43 52 20 2 9 27 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0866 ordered_query2933 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0279 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 43 62 12 20 2 22 18 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3527 ordered_query4166
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0634 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 62 43 12 1 1 25 16 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3546 ordered_query2893 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1016 (by decide +kernel) )) scalar065_10)

theorem coefficient_0779_0047 :
    rowColumnCheck integerGrams directData pair0779 47 = true :=
  row_decoded_column integerGrams directData pair0779 pair0047 47 pair_query0047.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0779 pair0047 23865452385123749400000000000 0 4 ((-4375064988034342296894599400) +
    ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0779 pair0047 12 53 0 47 (-4375064988034342296894599400) (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670) pair_query0779.permutations
    pair_query0047.permutations (row_hnum_of_cached_queries integerGrams directData pair0779 pair0047 779 47 17 1 6 0 20 1 1 (-4375064988034342296894599400) (-4375064988034342296894599400) _ _ IntegerQuarticData.holo1 pair_query0779
    pair_query0047 holo_map017 holo_dim1 holo_nums1 entry_holo1_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 0 47 53 64 1 10 8 40 1 1 (-35964312992178502628690843850) (-35964312992178502628690843850)
    IntegerQuarticData.mixed1 ordered_query0804 ordered_query3202 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0408 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    47 0 53 81 2 1 0 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query0851 ordered_query0053 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 0 47 12 81 2 17 10 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query3551
    ordered_query3161 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0486 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 47 0 12 64 1 18 0 40 1 1
    (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1 ordered_query3598 ordered_query0012 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0720
    (by decide +kernel) )) scalar057_05)

theorem coefficient_0779_0114 :
    rowColumnCheck integerGrams directData pair0779 114 = true :=
  row_decoded_column integerGrams directData pair0779 pair0114 114 pair_query0114.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0779 pair0114 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0779
    pair0114 12 53 1 48 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0779.permutations pair_query0114.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0779 pair0114 779 114 17 1 6 1 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0779 pair_query0114 holo_map017
    holo_dim1 holo_nums1 entry_holo1_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 1 48 53 72 2 10 6 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0805 ordered_query3269 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0286 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 48 1 53 89 3 1 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0852 ordered_query0120 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0018 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 53 1 48 12 89 3 11 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3552 ordered_query3228 mixed_map089
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 48 1 12 72 2 15 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3599 ordered_query0079 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0421 (by decide +kernel) )) scalar057_04)

theorem coefficient_0779_0180 :
    rowColumnCheck integerGrams directData pair0779 180 = true :=
  row_decoded_column integerGrams directData pair0779 pair0180 180 pair_query0180.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0779 pair0180 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0779
    pair0180 12 53 2 49 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0779.permutations pair_query0180.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0779 pair0180 779 180 17 1 6 2 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0779 pair_query0180 holo_map017
    holo_dim1 holo_nums1 entry_holo1_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 2 49 53 200 2 10 6 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0806 ordered_query3336 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0286 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 49 2 53 217 3 1 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0853 ordered_query0187 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0018 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 53 2 49 12 217 3 11 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3553 ordered_query3295 mixed_map217
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 49 2 12 200 2 15 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3600 ordered_query0146 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0421 (by decide +kernel) )) scalar057_04)

theorem coefficient_0779_0245 :
    rowColumnCheck integerGrams directData pair0779 245 = true :=
  row_decoded_column integerGrams directData pair0779 pair0245 245 pair_query0245.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0779 pair0245 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0779
    pair0245 12 53 3 50 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0779.permutations pair_query0245.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0779 pair0245 779 245 17 1 6 3 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0779 pair_query0245 holo_map017
    holo_dim1 holo_nums1 entry_holo1_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 3 50 53 192 2 10 6 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0807 ordered_query3403 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0286 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 50 3 53 209 3 1 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0854 ordered_query0254 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0018 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 53 3 50 12 209 3 11 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3554 ordered_query3362 mixed_map209
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 50 3 12 192 2 15 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3601 ordered_query0213 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0421 (by decide +kernel) )) scalar057_04)

theorem coefficient_0779_0309 :
    rowColumnCheck integerGrams directData pair0779 309 = true :=
  row_decoded_column integerGrams directData pair0779 pair0309 309 pair_query0309.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0779 pair0309 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0779 pair0309 12 53 4 51 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0779.permutations
    pair_query0309.permutations (row_hnum_of_cached_queries integerGrams directData pair0779 pair0309 779 309 17 1 6 4 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0779
    pair_query0309 holo_map017 holo_dim1 holo_nums1 entry_holo1_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 4 51 53 68 1 30 28 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0808 ordered_query3470 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1228 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 51 4 53 85 2 9 8 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0855 ordered_query0321 mixed_map085
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0260 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 4 51 12 85 2 19 18 28 (-1) (-1) (-42773871995809451815868459910)
    (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query3555 ordered_query3429 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0550 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 53 51 4 12 68 1 38 20 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query3602 ordered_query0280 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1540 (by decide +kernel) )) scalar057_01)

theorem coefficient_0779_0552 :
    rowColumnCheck integerGrams directData pair0779 552 = true :=
  row_decoded_column integerGrams directData pair0779 pair0552 552 pair_query0552.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0779 pair0552 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0779 pair0552 12 53 8 52 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0779.permutations
    pair_query0552.permutations (row_hnum_of_cached_queries integerGrams directData pair0779 pair0552 779 552 17 1 6 5 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0779
    pair_query0552 holo_map017 holo_dim1 holo_nums1 entry_holo1_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 8 52 53 4 1 30 28 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130)
    IntegerQuarticData.mixed1 ordered_query0812 ordered_query3537 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    52 8 53 21 2 9 8 28 1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0856 ordered_query0589 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0260 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 8 52 12 21 2 19 18 28 1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query3559
    ordered_query3496 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0550 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 52 8 12 4 1 38 20 40 1 1
    (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query3603 ordered_query0548 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1540
    (by decide +kernel) )) scalar057_01)

theorem coefficient_0779_0779 :
    rowColumnCheck integerGrams directData pair0779 779 = true :=
  row_decoded_column integerGrams directData pair0779 pair0779 779 pair_query0779.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0779 pair0779 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0779 pair0779 12 53 12 53 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query0779.permutations
    pair_query0779.permutations (row_hnum_of_cached_queries integerGrams directData pair0779 pair0779 779 779 17 1 6 6 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query0779
    pair_query0779 holo_map017 holo_dim1 holo_nums1 entry_holo1_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 12 53 53 0 0 12 53 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query0816 ordered_query3604 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0857 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 12 53 12 53 17 1 6 6 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query0857 ordered_query0857 First066Data.first066_mixed_map017
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0246 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 12 53 12 17 1 16 16 40 1 1 61196694236783576917137692000
    61196694236783576917137692000 IntegerQuarticData.mixed1 ordered_query3563 ordered_query3563 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0656 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 53 53 12 12 0 0 53 12 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query3604 ordered_query0816
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3563 (by decide +kernel) )) scalar057_06)

theorem coefficient_0779_0990 :
    rowColumnCheck integerGrams directData pair0779 990 = true :=
  row_decoded_column integerGrams directData pair0779 pair0990 990 pair_query0990.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0779 pair0990 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0779
    pair0990 12 53 16 54 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0779.permutations pair_query0990.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0779 pair0990 779 990 17 1 6 7 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0779 pair_query0990 holo_map017
    holo_dim1 holo_nums1 entry_holo1_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 16 54 53 66 2 1 15 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0820 ordered_query3671 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 54 16 53 83 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0858 ordered_query1125 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 53 16 54 12 83 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3567 ordered_query3630 mixed_map083
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 54 16 12 66 2 6 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3605 ordered_query1084 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0178 (by decide +kernel) )) scalar057_04)

theorem coefficient_0779_1320 :
    rowColumnCheck integerGrams directData pair0779 1320 = true :=
  row_decoded_column integerGrams directData pair0779 pair1320 1320 pair_query1320.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0779 pair1320 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0779
    pair1320 12 53 23 55 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0779.permutations pair_query1320.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0779 pair1320 779 1320 17 1 6 8 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0779 pair_query1320 holo_map017
    holo_dim1 holo_nums1 entry_holo1_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 23 55 53 98 2 1 15 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0827 ordered_query3738 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 55 23 53 115 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0859 ordered_query1594 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 53 23 55 12 115 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3574 ordered_query3697 mixed_map115
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 55 23 12 98 2 6 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3606 ordered_query1553 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0178 (by decide +kernel) )) scalar057_04)

theorem coefficient_0779_1601 :
    rowColumnCheck integerGrams directData pair0779 1601 = true :=
  row_decoded_column integerGrams directData pair0779 pair1601 1601 pair_query1601.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0779 pair1601 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0779
    pair1601 12 53 30 56 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0779.permutations pair_query1601.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0779 pair1601 779 1601 17 1 6 9 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0779 pair_query1601 holo_map017
    holo_dim1 holo_nums1 entry_holo1_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 30 56 53 96 2 1 15 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0834 ordered_query3805 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 56
    30 53 113 3 0 1 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0860 ordered_query2063 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 30 56 12 113 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250
    IntegerQuarticData.mixed3 ordered_query3581 ordered_query3764 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 53 56 30 12 96 2 6 10 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3607 ordered_query2022 First066Data.first066_mixed_map096
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0178 (by decide +kernel) )) scalar057_04)

theorem coefficient_0779_1833 :
    rowColumnCheck integerGrams directData pair0779 1833 = true :=
  row_decoded_column integerGrams directData pair0779 pair1833 1833 pair_query1833.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0779 pair1833 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0779 pair1833 12 53 37 57 0 0 0 0 0 pair_query0779.permutations pair_query1833.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0779 pair1833 779 1833 17 1 6 10 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0779 pair_query1833 holo_map017 holo_dim1 holo_nums1 entry_holo1_0130 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    37 57 53 65 2 1 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0841 ordered_query3872 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0052 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 57 37 53 80 2 1 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0861 ordered_query2532 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 37 57 12 80 2 21 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3588 ordered_query3831
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0598 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 57 37 12 65 2 21 10 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3608 ordered_query2491 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0598 (by decide +kernel) )) scalar065_10)

theorem coefficient_0779_1863 :
    rowColumnCheck integerGrams directData pair0779 1863 = true :=
  row_decoded_column integerGrams directData pair0779 pair1863 1863 pair_query1863.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0779 pair1863 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0779 pair1863 12 53 38 58 0 0 0 0 0 pair_query0779.permutations pair_query1863.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0779 pair1863 779 1863 17 1 6 11 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0779 pair_query1863 holo_map017 holo_dim1 holo_nums1 entry_holo1_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    38 58 53 73 3 1 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0842 ordered_query3939 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0034 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 58 38 53 88 3 1 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0862 ordered_query2599 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 38 58 12 88 3 15 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3589 ordered_query3898 mixed_map088 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0278 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 58 38 12 73 3 15 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3609 ordered_query2558 mixed_map073
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0278 (by decide +kernel) )) scalar065_10)

theorem coefficient_0779_1892 :
    rowColumnCheck integerGrams directData pair0779 1892 = true :=
  row_decoded_column integerGrams directData pair0779 pair1892 1892 pair_query1892.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0779 pair1892 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0779 pair1892 12 53 39 59 0 0 0 0 0 pair_query0779.permutations pair_query1892.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0779 pair1892 779 1892 17 1 6 12 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0779 pair_query1892 holo_map017 holo_dim1 holo_nums1 entry_holo1_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    39 59 53 201 3 1 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0843 ordered_query4006 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0034 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 59 39 53 216 3 1 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0863 ordered_query2666 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 39 59 12 216 3 15 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3590 ordered_query3965 mixed_map216 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0278 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 59 39 12 201 3 15 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3610 ordered_query2625 mixed_map201
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0278 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
