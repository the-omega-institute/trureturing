/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First008/Proofs/ColumnBatches/Batch008
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First008/Proofs/ColumnBatches/Batch008.coefficient_0548_0548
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part02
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

theorem coefficient_0548_0548 :
    rowColumnCheck integerGrams directData pair0548 548 = true :=
  row_decoded_column integerGrams directData pair0548 pair0548 548 pair_query0548.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0548 pair0548 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0548 pair0548 8 48 8 48 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0548.permutations
    pair_query0548.permutations (row_hnum_of_cached_queries integerGrams directData pair0548 pair0548 548 548 93 3 1 1 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0548
    pair_query0548 holo_map093 holo_dim3 holo_nums3 entry_holo3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 8 48 48 0 0 8 48 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0544 ordered_query3264 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0584 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 48 8 48 93 3 1 1 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0584 ordered_query0584 mixed_map093 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 8 48 8 93 3 8 8 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query3224 ordered_query3224 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48
    48 8 8 0 0 48 8 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3264 ordered_query0544 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3224 (by decide +kernel) )) scalar030_06)

theorem coefficient_0548_0605 :
    rowColumnCheck integerGrams directData pair0548 605 = true :=
  row_decoded_column integerGrams directData pair0548 pair0605 605 pair_query0605.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0548 pair0605 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0548
    pair0605 8 48 9 47 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0548.permutations pair_query0605.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0548 pair0605 548 605 93 3 1 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0548 pair_query0605 holo_map093
    holo_dim3 holo_nums3 entry_holo3_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 9 47 48 8 1 2 8 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0545
    ordered_query3197 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 47 9 48 85 2 1 2 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0583 ordered_query0651 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0030 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 48 9 47 8 85 2 11 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3225 ordered_query3157 mixed_map085
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 47 9 8 8 1 18 12 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3263 ordered_query0611 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0732 (by decide +kernel) )) scalar030_03)

theorem coefficient_0548_0665 :
    rowColumnCheck integerGrams directData pair0548 665 = true :=
  row_decoded_column integerGrams directData pair0548 pair0665 665 pair_query0665.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0548 pair0665 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0548 pair0665 8 48 10 50 0 0 0 0 0 pair_query0548.permutations pair_query0665.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0548 pair0665 548 665 93 3 1 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0548 pair_query0665 holo_map093 holo_dim3 holo_nums3 entry_holo3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 10 50
    48 136 1 2 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0546 ordered_query3398 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0118 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 50 10 48 213 3 1 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0586 ordered_query0718 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 10 50 8 213 3 10 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3226 ordered_query3358 mixed_map213 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 50 10 8 136 1 28 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3266 ordered_query0678
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1132 (by decide +kernel) )) scalar065_10)

theorem coefficient_0548_0720 :
    rowColumnCheck integerGrams directData pair0548 720 = true :=
  row_decoded_column integerGrams directData pair0548 pair0720 720 pair_query0720.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0548 pair0720 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0548 pair0720 8 48 11 49 0 0 0 0 0 pair_query0548.permutations pair_query0720.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0548 pair0720 548 720 93 3 1 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0548 pair_query0720 holo_map093 holo_dim3 holo_nums3 entry_holo3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 11 49
    48 128 1 2 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0547 ordered_query3331 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0108 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 49 11 48 221 3 1 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0585 ordered_query0785 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 11 49 8 221 3 9 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3227 ordered_query3291 mixed_map221 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 49 11 8 128 1 38 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3265 ordered_query0745
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1532 (by decide +kernel) )) scalar065_10)

theorem coefficient_0548_0831 :
    rowColumnCheck integerGrams directData pair0548 831 = true :=
  row_decoded_column integerGrams directData pair0548 pair0831 831 pair_query0831.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0548 pair0831 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0548 pair0831 8 48 13 51 0 0 0 0 0 pair_query0548.permutations pair_query0831.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0548 pair0831 548 831 93 3 1 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0548 pair_query0831 holo_map093 holo_dim3 holo_nums3 entry_holo3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 13
    51 48 12 2 20 15 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0549 ordered_query3465 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0575 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 51 13 48 81 2 8 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0587 ordered_query0919 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 13 51 8 81 2 11 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3229 ordered_query3425 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0327 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 51 13 8 12 2 6 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3267 ordered_query0879 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0193 (by decide +kernel) )) scalar065_10)

theorem coefficient_0548_1867 :
    rowColumnCheck integerGrams directData pair0548 1867 = true :=
  row_decoded_column integerGrams directData pair0548 pair1867 1867 pair_query1867.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0548 pair1867 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0548 pair1867 8 48 38 62 0 0 0 0 0 pair_query0548.permutations pair_query1867.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0548 pair1867 548 1867 93 3 1 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0548 pair_query1867 holo_map093 holo_dim3 holo_nums3 entry_holo3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 38
    62 48 77 3 1 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0574 ordered_query4202 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0035 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 62 38 48 16 1 5 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0598 ordered_query2594 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0231 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 38 62 8 16 1 21 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3254 ordered_query4162 First066Data.first066_mixed_map016
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0855 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 62 38 8 77 3 14 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3278
    ordered_query2554 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0260 (by decide +kernel) )) scalar065_10)

theorem coefficient_0548_1969 :
    rowColumnCheck integerGrams directData pair0548 1969 = true :=
  row_decoded_column integerGrams directData pair0548 pair1969 1969 pair_query1969.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0548 pair1969 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0548 pair1969 8 48 42 58 0 0 0 0 0 pair_query0548.permutations pair_query1969.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0548 pair1969 548 1969 93 3 1 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0548 pair_query1969 holo_map093 holo_dim3 holo_nums3 entry_holo3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 42
    58 48 1 1 5 31 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0578 ordered_query3934 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0231 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 58 42 48 92 3 1 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0594 ordered_query2862 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 42 58 8 92 3 14 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3258 ordered_query3894 mixed_map092 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0260 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 58 42 8 1 1 21 15 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3274 ordered_query2822
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0855 (by decide +kernel) )) scalar065_10)

theorem coefficient_0549_0183 :
    rowColumnCheck integerGrams directData pair0549 183 = true :=
  row_decoded_column integerGrams directData pair0549 pair0183 183 pair_query0183.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0549 pair0183 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0549
    pair0183 8 49 2 52 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0549.permutations pair_query0183.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0549 pair0183 549 183 221 3 1 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0549 pair_query0183 holo_map221
    holo_dim3 holo_nums3 entry_holo3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 2 52 49 204 2 10 15 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0538 ordered_query3533 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 52 2 49 17 1 5 2 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0588 ordered_query0183 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0202 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 2 52 8 17 1 12 15 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3285
    ordered_query3492 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0495 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 52 2 8 204 2 6 1 28 1
    1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3335 ordered_query0142 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0169
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0549_0434 :
    rowColumnCheck integerGrams directData pair0549 434 = true :=
  row_decoded_column integerGrams directData pair0549 pair0434 434 pair_query0434.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0549 pair0434 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0549 pair0434 8 49 6 53 0 0 0 0 0 pair_query0549.permutations pair_query0434.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0549 pair0434 549 434 221 3 1 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0549 pair_query0434 holo_map221 holo_dim3 holo_nums3 entry_holo3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 6
    53 49 200 2 20 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0542 ordered_query3600 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0575 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 53 6 49 21 2 8 3 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0589 ordered_query0451 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 6 53 8 21 2 12 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3289 ordered_query3559 mixed_map021 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0355 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 53 6 8 200 2 6 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3336 ordered_query0410 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0193 (by decide +kernel) )) scalar065_10)

theorem coefficient_0549_0549 :
    rowColumnCheck integerGrams directData pair0549 549 = true :=
  row_decoded_column integerGrams directData pair0549 pair0549 549 pair_query0549.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0549 pair0549 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0549 pair0549 8 49 8 49 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0549.permutations
    pair_query0549.permutations (row_hnum_of_cached_queries integerGrams directData pair0549 pair0549 549 549 221 3 1 1 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0549
    pair_query0549 holo_map221 holo_dim3 holo_nums3 entry_holo3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 8 49 49 0 0 8 49 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0544 ordered_query3332 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0585 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 49 8 49 221 3 1 1 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0585 ordered_query0585 mixed_map221 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 8 49 8 221 3 8 8 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query3291 ordered_query3291 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49
    49 8 8 0 0 49 8 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3332 ordered_query0544 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3291 (by decide +kernel) )) scalar030_06)

theorem coefficient_0549_0608 :
    rowColumnCheck integerGrams directData pair0549 608 = true :=
  row_decoded_column integerGrams directData pair0549 pair0608 608 pair_query0608.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0549 pair0608 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0549 pair0608 8 49 9 50 0 0 0 0 0 pair_query0549.permutations pair_query0608.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0549 pair0608 549 608 221 3 1 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0549 pair_query0608 holo_map221 holo_dim3 holo_nums3 entry_holo3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 9
    50 49 8 1 2 38 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0545 ordered_query3399 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0118 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 50 9 49 213 3 1 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0586 ordered_query0652 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0022
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 9 50 8 213 3 9 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3292 ordered_query3358 mixed_map213 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 50 9 8 8 1 28 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3333 ordered_query0611 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1132 (by decide +kernel) )) scalar065_10)

theorem coefficient_0549_0662 :
    rowColumnCheck integerGrams directData pair0549 662 = true :=
  row_decoded_column integerGrams directData pair0549 pair0662 662 pair_query0662.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0549 pair0662 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0549
    pair0662 8 49 10 47 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0549.permutations pair_query0662.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0549 pair0662 549 662 221 3 1 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0549 pair_query0662 holo_map221
    holo_dim3 holo_nums3 entry_holo3_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 10 47 49 136 1 2 8 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0546 ordered_query3198 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 47 10 49 85 2 1 3 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0583 ordered_query0719 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0031 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 49 10 47 8 85 2 12 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3293 ordered_query3157 mixed_map085
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0346 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 47 10 8 136 1 18 12 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3330 ordered_query0678 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0732 (by decide +kernel) )) scalar030_03)

theorem coefficient_0549_0719 :
    rowColumnCheck integerGrams directData pair0549 719 = true :=
  row_decoded_column integerGrams directData pair0549 pair0719 719 pair_query0719.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0549 pair0719 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0549 pair0719 8 49 11 48 0 0 0 0 0 pair_query0549.permutations pair_query0719.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0549 pair0719 549 719 221 3 1 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0549 pair_query0719 holo_map221 holo_dim3 holo_nums3 entry_holo3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 11
    48 49 128 1 2 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0547 ordered_query3265 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0118 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 48 11 49 93 3 1 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0584 ordered_query0786 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 11 48 8 93 3 9 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3294 ordered_query3224 mixed_map093 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 48 11 8 128 1 28 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3331 ordered_query0745
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1132 (by decide +kernel) )) scalar065_10)

theorem coefficient_0549_0884 :
    rowColumnCheck integerGrams directData pair0549 884 = true :=
  row_decoded_column integerGrams directData pair0549 pair0884 884 pair_query0884.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0549 pair0884 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0549 pair0884 8 49 14 51 0 0 0 0 0 pair_query0549.permutations pair_query0884.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0549 pair0884 549 884 221 3 1 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0549 pair_query0884 holo_map221 holo_dim3 holo_nums3 entry_holo3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 14
    51 49 140 2 20 15 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0550 ordered_query3466 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0575 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 51 14 49 81 2 8 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0587 ordered_query0987 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 14 51 8 81 2 12 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3297 ordered_query3425 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0355 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 51 14 8 140 2 6 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3334 ordered_query0946 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0193 (by decide +kernel) )) scalar065_10)

theorem coefficient_0549_1895 :
    rowColumnCheck integerGrams directData pair0549 1895 = true :=
  row_decoded_column integerGrams directData pair0549 pair1895 1895 pair_query1895.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0549 pair1895 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0549 pair1895 8 49 39 62 0 0 0 0 0 pair_query0549.permutations pair_query1895.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0549 pair1895 549 1895 221 3 1 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0549 pair_query1895 holo_map221 holo_dim3 holo_nums3 entry_holo3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    39 62 49 205 3 1 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0575 ordered_query4203 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0035 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 62 39 49 16 1 5 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0598 ordered_query2662 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 39 62 8 16 1 22 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3322 ordered_query4162
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0895 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 62 39 8 205 3 14 8 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3345 ordered_query2621 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0260 (by decide +kernel) )) scalar065_10)

theorem coefficient_0549_1970 :
    rowColumnCheck integerGrams directData pair0549 1970 = true :=
  row_decoded_column integerGrams directData pair0549 pair1970 1970 pair_query1970.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0549 pair1970 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0549 pair1970 8 49 42 59 0 0 0 0 0 pair_query0549.permutations pair_query1970.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0549 pair1970 549 1970 221 3 1 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0549 pair_query1970 holo_map221 holo_dim3 holo_nums3 entry_holo3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    42 59 49 1 1 5 32 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0578 ordered_query4002 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0232 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 59 42 49 220 3 1 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0595 ordered_query2863 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 42 59 8 220 3 14 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3325 ordered_query3961 mixed_map220 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0260 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 59 42 8 1 1 22 15 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3342 ordered_query2822
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0895 (by decide +kernel) )) scalar065_10)

theorem coefficient_0550_0247 :
    rowColumnCheck integerGrams directData pair0550 247 = true :=
  row_decoded_column integerGrams directData pair0550 pair0247 247 pair_query0247.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0550 pair0247 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0550
    pair0247 8 50 3 52 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0550.permutations pair_query0247.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0550 pair0247 550 247 213 3 1 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0550 pair_query0247 holo_map213
    holo_dim3 holo_nums3 entry_holo3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 3 52 50 196 2 10 15 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0539 ordered_query3534 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 52 3 50 17 1 5 3 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0588 ordered_query0251 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0203 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 3 52 8 17 1 13 15 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3353
    ordered_query3492 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0535 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 52 3 8 196 2 6 1 28 1
    1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3402 ordered_query0209 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0169
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0550_0494 :
    rowColumnCheck integerGrams directData pair0550 494 = true :=
  row_decoded_column integerGrams directData pair0550 pair0494 494 pair_query0494.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0550 pair0494 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0550 pair0494 8 50 7 53 0 0 0 0 0 pair_query0550.permutations pair_query0494.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0550 pair0494 550 494 213 3 1 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0550 pair_query0494 holo_map213 holo_dim3 holo_nums3 entry_holo3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 7
    53 50 192 2 20 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0543 ordered_query3601 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0575 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 53 7 50 21 2 8 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0589 ordered_query0519 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 7 53 8 21 2 13 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3357 ordered_query3559 mixed_map021 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0383 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 53 7 8 192 2 6 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3403 ordered_query0477 mixed_map192
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0193 (by decide +kernel) )) scalar065_10)

theorem coefficient_0550_0550 :
    rowColumnCheck integerGrams directData pair0550 550 = true :=
  row_decoded_column integerGrams directData pair0550 pair0550 550 pair_query0550.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0550 pair0550 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0550 pair0550 8 50 8 50 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0550.permutations
    pair_query0550.permutations (row_hnum_of_cached_queries integerGrams directData pair0550 pair0550 550 550 213 3 1 1 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0550
    pair_query0550 holo_map213 holo_dim3 holo_nums3 entry_holo3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 8 50 50 0 0 8 50 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0544 ordered_query3400 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0586 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 50 8 50 213 3 1 1 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0586 ordered_query0586 mixed_map213 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 8 50 8 213 3 8 8 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query3358 ordered_query3358 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50
    50 8 8 0 0 50 8 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3400 ordered_query0544 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3358 (by decide +kernel) )) scalar030_06)

theorem coefficient_0550_0607 :
    rowColumnCheck integerGrams directData pair0550 607 = true :=
  row_decoded_column integerGrams directData pair0550 pair0607 607 pair_query0607.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0550 pair0607 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0550 pair0607 8 50 9 49 0 0 0 0 0 pair_query0550.permutations pair_query0607.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0550 pair0607 550 607 213 3 1 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0550 pair_query0607 holo_map213 holo_dim3 holo_nums3 entry_holo3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 9
    49 50 8 1 2 28 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0545 ordered_query3333 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0108 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 49 9 50 221 3 1 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0585 ordered_query0653 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0021
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 9 49 8 221 3 10 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3359 ordered_query3291 mixed_map221 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 49 9 8 8 1 38 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3399 ordered_query0611 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1532 (by decide +kernel) )) scalar065_10)

theorem coefficient_0550_0663 :
    rowColumnCheck integerGrams directData pair0550 663 = true :=
  row_decoded_column integerGrams directData pair0550 pair0663 663 pair_query0663.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0550 pair0663 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0550 pair0663 8 50 10 48 0 0 0 0 0 pair_query0550.permutations pair_query0663.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0550 pair0663 550 663 213 3 1 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0550 pair_query0663 holo_map213 holo_dim3 holo_nums3 entry_holo3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 10
    48 50 136 1 2 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0546 ordered_query3266 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0108 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 48 10 50 93 3 1 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0584 ordered_query0720 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 10 48 8 93 3 10 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3360 ordered_query3224 mixed_map093 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 48 10 8 136 1 38 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3398 ordered_query0678
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1532 (by decide +kernel) )) scalar065_10)

theorem coefficient_0550_0718 :
    rowColumnCheck integerGrams directData pair0550 718 = true :=
  row_decoded_column integerGrams directData pair0550 pair0718 718 pair_query0718.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0550 pair0718 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0550
    pair0718 8 50 11 47 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0550.permutations pair_query0718.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0550 pair0718 550 718 213 3 1 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0550 pair_query0718 holo_map213
    holo_dim3 holo_nums3 entry_holo3_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 11 47 50 128 1 2 8 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0547 ordered_query3199 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 47 11 50 85 2 1 4 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0583 ordered_query0787 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0032 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 50 11 47 8 85 2 13 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3361 ordered_query3157 mixed_map085
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0374 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 47 11 8 128 1 18 12 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3397 ordered_query0745 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0732 (by decide +kernel) )) scalar030_03)

theorem coefficient_0550_0936 :
    rowColumnCheck integerGrams directData pair0550 936 = true :=
  row_decoded_column integerGrams directData pair0550 pair0936 936 pair_query0936.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0550 pair0936 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0550 pair0936 8 50 15 51 0 0 0 0 0 pair_query0550.permutations pair_query0936.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0550 pair0936 550 936 213 3 1 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0550 pair_query0936 holo_map213 holo_dim3 holo_nums3 entry_holo3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 15
    51 50 132 2 20 15 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0551 ordered_query3467 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0575 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 51 15 50 81 2 8 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0587 ordered_query1055 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 15 51 8 81 2 13 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3365 ordered_query3425 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0383 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 51 15 8 132 2 6 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3401 ordered_query1013 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0193 (by decide +kernel) )) scalar065_10)

theorem coefficient_0550_1922 :
    rowColumnCheck integerGrams directData pair0550 1922 = true :=
  row_decoded_column integerGrams directData pair0550 pair1922 1922 pair_query1922.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0550 pair1922 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0550 pair1922 8 50 40 62 0 0 0 0 0 pair_query0550.permutations pair_query1922.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0550 pair1922 550 1922 213 3 1 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0550 pair_query1922 holo_map213 holo_dim3 holo_nums3 entry_holo3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    40 62 50 197 3 1 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0576 ordered_query4204 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0035 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 62 40 50 16 1 5 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0598 ordered_query2730 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 40 62 8 16 1 23 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3390 ordered_query4162
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0935 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 62 40 8 197 3 14 8 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3412 ordered_query2688 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0260 (by decide +kernel) )) scalar065_10)

theorem coefficient_0550_1971 :
    rowColumnCheck integerGrams directData pair0550 1971 = true :=
  row_decoded_column integerGrams directData pair0550 pair1971 1971 pair_query1971.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0550 pair1971 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0550 pair1971 8 50 42 60 0 0 0 0 0 pair_query0550.permutations pair_query1971.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0550 pair1971 550 1971 213 3 1 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0550 pair_query1971 holo_map213 holo_dim3 holo_nums3 entry_holo3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    42 60 50 1 1 5 33 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0578 ordered_query4070 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0233 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 60 42 50 212 3 1 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0596 ordered_query2864 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 42 60 8 212 3 14 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3392 ordered_query4028 mixed_map212 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0260 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 60 42 8 1 1 23 15 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3410 ordered_query2822
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0935 (by decide +kernel) )) scalar065_10)

theorem coefficient_0551_0053 :
    rowColumnCheck integerGrams directData pair0551 53 = true :=
  row_decoded_column integerGrams directData pair0551 pair0053 53 pair_query0053.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0551 pair0053 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0551 pair0053 8 51 0 53 0 0 0 0 0 pair_query0551.permutations pair_query0053.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0551 pair0053 551 53 81 2 8 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0551 pair_query0053 holo_map081 holo_dim2 holo_nums2 entry_holo2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 0
    53 51 68 1 10 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0536 ordered_query3602 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0438 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 53 0 51 21 2 8 0 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0589 ordered_query0051 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 0 53 8 21 2 17 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3417 ordered_query3559 mixed_map021 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0495 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 53 0 8 68 1 28 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3470 ordered_query0008 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1120 (by decide +kernel) )) scalar065_10)

theorem coefficient_0551_0310 :
    rowColumnCheck integerGrams directData pair0551 310 = true :=
  row_decoded_column integerGrams directData pair0551 pair0310 310 pair_query0310.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0551 pair0310 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0551 pair0310 8 51 4 52 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0551.permutations
    pair_query0310.permutations (row_hnum_of_cached_queries integerGrams directData pair0551 pair0310 551 310 81 2 8 9 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query0551 pair_query0310 holo_map081 holo_dim2 holo_nums2 entry_holo2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 4 52 51 64 1 20 28 40 (-1) (-1) (-12648297200492626168200029325)
    (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0540 ordered_query3535 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0828 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 52 4 51 17 1 5 4 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0588 ordered_query0319 First066Data.first066_mixed_map017
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0204 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 4 52 8 17 1 14 15 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query3421 ordered_query3492 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0575 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 52 4 8 64 1 38 30 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query3469 ordered_query0276 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1550 (by decide +kernel) )) scalar030_02)

theorem coefficient_0551_0551 :
    rowColumnCheck integerGrams directData pair0551 551 = true :=
  row_decoded_column integerGrams directData pair0551 pair0551 551 pair_query0551.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0551 pair0551 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0551 pair0551 8 51 8 51 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0551.permutations
    pair_query0551.permutations (row_hnum_of_cached_queries integerGrams directData pair0551 pair0551 551 551 81 2 8 8 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0551
    pair_query0551 holo_map081 holo_dim2 holo_nums2 entry_holo2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 8 51 51 0 0 8 51 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0544 ordered_query3468 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0587 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 51 8 51 81 2 8 8 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0587 ordered_query0587 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 8 51 8 81 2 19 19 28 (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query3425 ordered_query3425 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0551 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    51 8 8 0 0 51 8 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query3468 ordered_query0544 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3425 (by decide +kernel) )) scalar047_03)

theorem coefficient_0551_0773 :
    rowColumnCheck integerGrams directData pair0551 773 = true :=
  row_decoded_column integerGrams directData pair0551 pair0773 773 pair_query0773.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0551 pair0773 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0551 pair0773 8 51 12 47 0 0 0 0 0 pair_query0551.permutations pair_query0773.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0551 pair0773 551 773 81 2 8 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0551 pair_query0773 holo_map081 holo_dim2 holo_nums2 entry_holo2_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 12
    47 51 4 1 20 8 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0548 ordered_query3200 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0808 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 47 12 51 85 2 1 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0583 ordered_query0855 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0037
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 12 47 8 85 2 18 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3429 ordered_query3157 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0514 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 47 12 8 4 1 18 30 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3464 ordered_query0812 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0750 (by decide +kernel) )) scalar065_10)

theorem coefficient_0551_0828 :
    rowColumnCheck integerGrams directData pair0551 828 = true :=
  row_decoded_column integerGrams directData pair0551 pair0828 828 pair_query0828.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0551 pair0828 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0551 pair0828 8 51 13 48 0 0 0 0 0 pair_query0551.permutations pair_query0828.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0551 pair0828 551 828 81 2 8 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0551 pair_query0828 holo_map081 holo_dim2 holo_nums2 entry_holo2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 13
    48 51 12 2 20 6 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0549 ordered_query3267 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0566 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 48 13 51 93 3 1 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0584 ordered_query0922 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0024
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 13 48 8 93 3 12 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3430 ordered_query3224 mixed_map093 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 48 13 8 12 2 15 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3465 ordered_query0879 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0445 (by decide +kernel) )) scalar065_10)

theorem coefficient_0551_0882 :
    rowColumnCheck integerGrams directData pair0551 882 = true :=
  row_decoded_column integerGrams directData pair0551 pair0882 882 pair_query0882.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0551 pair0882 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0551 pair0882 8 51 14 49 0 0 0 0 0 pair_query0551.permutations pair_query0882.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0551 pair0882 551 882 81 2 8 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0551 pair_query0882 holo_map081 holo_dim2 holo_nums2 entry_holo2_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 14
    49 51 140 2 20 6 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0550 ordered_query3334 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0566 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 49 14 51 221 3 1 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0585 ordered_query0989 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 14 49 8 221 3 12 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3431 ordered_query3291 mixed_map221 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 49 14 8 140 2 15 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3466 ordered_query0946 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0445 (by decide +kernel) )) scalar065_10)

theorem coefficient_0551_0935 :
    rowColumnCheck integerGrams directData pair0551 935 = true :=
  row_decoded_column integerGrams directData pair0551 pair0935 935 pair_query0935.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0551 pair0935 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0551 pair0935 8 51 15 50 0 0 0 0 0 pair_query0551.permutations pair_query0935.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0551 pair0935 551 935 81 2 8 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0551 pair_query0935 holo_map081 holo_dim2 holo_nums2 entry_holo2_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 15
    50 51 132 2 20 6 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0551 ordered_query3401 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0566 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 50 15 51 213 3 1 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0586 ordered_query1056 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 15 50 8 213 3 12 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3432 ordered_query3358 mixed_map213 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 50 15 8 132 2 15 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3467 ordered_query1013 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0445 (by decide +kernel) )) scalar065_10)

theorem coefficient_0551_1275 :
    rowColumnCheck integerGrams directData pair0551 1275 = true :=
  row_decoded_column integerGrams directData pair0551 pair1275 1275 pair_query1275.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0551 pair1275 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0551 pair1275 8 51 22 54 0 0 0 0 0 pair_query0551.permutations pair_query1275.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0551 pair1275 551 1275 81 2 8 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0551 pair_query1275 holo_map081 holo_dim2 holo_nums2 entry_holo2_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    22 54 51 6 2 8 15 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0558 ordered_query3669 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0239 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 54 22 51 87 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0590 ordered_query1525 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 22 54 8 87 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3439 ordered_query3626 mixed_map087 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 54 22 8 6 2 6 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3471 ordered_query1482 mixed_map006
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0187 (by decide +kernel) )) scalar065_10)

theorem coefficient_0551_1563 :
    rowColumnCheck integerGrams directData pair0551 1563 = true :=
  row_decoded_column integerGrams directData pair0551 pair1563 1563 pair_query1563.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0551 pair1563 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0551 pair1563 8 51 29 55 0 0 0 0 0 pair_query0551.permutations pair_query1563.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0551 pair1563 551 1563 81 2 8 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0551 pair_query1563 holo_map081 holo_dim2 holo_nums2 entry_holo2_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    29 55 51 38 2 8 15 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0565 ordered_query3736 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0239 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 55 29 51 119 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0591 ordered_query1994 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 29 55 8 119 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3446 ordered_query3693 mixed_map119 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 55 29 8 38 2 6 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3472 ordered_query1951 mixed_map038
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0187 (by decide +kernel) )) scalar065_10)

theorem coefficient_0551_1802 :
    rowColumnCheck integerGrams directData pair0551 1802 = true :=
  row_decoded_column integerGrams directData pair0551 pair1802 1802 pair_query1802.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0551 pair1802 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0551 pair1802 8 51 36 56 0 0 0 0 0 pair_query0551.permutations pair_query1802.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0551 pair1802 551 1802 81 2 8 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0551 pair_query1802 holo_map081 holo_dim2 holo_nums2 entry_holo2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    36 56 51 36 2 8 15 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0572 ordered_query3803 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0239 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 56 36 51 117 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0592 ordered_query2463 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 36 56 8 117 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3453 ordered_query3760
    First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 56 36 8 36 2 6 19 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3473 ordered_query2420 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0187 (by decide +kernel) )) scalar065_10)

theorem coefficient_0551_1839 :
    rowColumnCheck integerGrams directData pair0551 1839 = true :=
  row_decoded_column integerGrams directData pair0551 pair1839 1839 pair_query1839.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0551 pair1839 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0551
    pair1839 8 51 37 63 (-181455657647865285794310501300) 8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730 pair_query0551.permutations pair_query1839.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0551 pair1839 551 1839 81 2 8 10 14 (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0551 pair_query1839
    holo_map081 holo_dim2 holo_nums2 entry_holo2_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 37 63 51 69 2 1 27 28 1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730
    IntegerQuarticData.mixed2 ordered_query0573 ordered_query4272 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    63 37 51 20 2 8 24 28 1 (-1) (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query0599 ordered_query2530 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 37 63 8 20 2 21 19 28 (-1) 1 (-34242231940427512342629963675) 34242231940427512342629963675
    IntegerQuarticData.mixed2 ordered_query3454 ordered_query4229 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0607 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 51 63 37 8 69 2 22 10 28 (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query3480 ordered_query2487 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0626 (by decide +kernel) )) scalar047_01)

theorem coefficient_0551_1948 :
    rowColumnCheck integerGrams directData pair0551 1948 = true :=
  row_decoded_column integerGrams directData pair0551 pair1948 1948 pair_query1948.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0551 pair1948 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0551 pair1948 8 51 41 62 0 0 0 0 0 pair_query0551.permutations pair_query1948.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0551 pair1948 551 1948 81 2 8 13 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0551 pair_query1948 holo_map081 holo_dim2 holo_nums2 entry_holo2_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    41 62 51 65 2 8 26 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0577 ordered_query4205 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0250 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 62 41 51 16 1 5 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0598 ordered_query2798 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0234 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 41 62 8 16 1 24 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3458 ordered_query4162
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0975 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 62 41 8 65 2 23 19 28 (-1) (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3479 ordered_query2755 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0663 (by decide +kernel) )) scalar065_10)

theorem coefficient_0551_1972 :
    rowColumnCheck integerGrams directData pair0551 1972 = true :=
  row_decoded_column integerGrams directData pair0551 pair1972 1972 pair_query1972.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0551 pair1972 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0551 pair1972 8 51 42 61 0 0 0 0 0 pair_query0551.permutations pair_query1972.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0551 pair1972 551 1972 81 2 8 12 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0551 pair_query1972 holo_map081 holo_dim2 holo_nums2 entry_holo2_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    42 61 51 1 1 5 34 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0578 ordered_query4138 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0234 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 61 42 51 80 2 8 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0597 ordered_query2865 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0250 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 42 61 8 80 2 23 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3459 ordered_query4095
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0663 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 61 42 8 1 1 24 15 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3478 ordered_query2822 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0975 (by decide +kernel) )) scalar065_10)

theorem coefficient_0551_1992 :
    rowColumnCheck integerGrams directData pair0551 1992 = true :=
  row_decoded_column integerGrams directData pair0551 pair1992 1992 pair_query1992.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0551 pair1992 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0551 pair1992 8 51 43 57 181455657647865285794310501300 (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675) pair_query0551.permutations
    pair_query1992.permutations (row_hnum_of_cached_queries integerGrams directData pair0551 pair1992 551 1992 81 2 8 11 14 (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0551
    pair_query1992 holo_map081 holo_dim2 holo_nums2 entry_holo2_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 43 57 51 5 2 8 24 28 1 1 (-34243527198477718498674462165) (-34243527198477718498674462165)
    IntegerQuarticData.mixed2 ordered_query0579 ordered_query3870 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    57 43 51 84 2 1 27 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0593 ordered_query2932 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 43 57 8 84 2 22 10 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query3460 ordered_query3827 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0626 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 51 57 43 8 5 2 21 19 28 1 1 (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2 ordered_query3474 ordered_query2889 mixed_map005 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0607 (by decide +kernel) )) scalar030_00)

theorem coefficient_0552_0047 :
    rowColumnCheck integerGrams directData pair0552 47 = true :=
  row_decoded_column integerGrams directData pair0552 pair0047 47 pair_query0047.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0552 pair0047 23865452385123749400000000000 0 4 ((-4375064988034342296894599400) +
    ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0552 pair0047 8 52 0 47 (-4375064988034342296894599400) (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670) pair_query0552.permutations
    pair_query0047.permutations (row_hnum_of_cached_queries integerGrams directData pair0552 pair0047 552 47 17 1 5 0 20 1 1 (-4375064988034342296894599400) (-4375064988034342296894599400) _ _ IntegerQuarticData.holo1 pair_query0552
    pair_query0047 holo_map017 holo_dim1 holo_nums1 entry_holo1_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 0 47 52 68 1 10 8 40 1 1 (-35964312992178502628690843850) (-35964312992178502628690843850)
    IntegerQuarticData.mixed1 ordered_query0536 ordered_query3201 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0408 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    47 0 52 85 2 1 0 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query0583 ordered_query0052 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 0 47 8 85 2 17 10 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query3484
    ordered_query3157 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0486 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 47 0 8 68 1 18 0 40 1 1
    (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1 ordered_query3531 ordered_query0008 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0720
    (by decide +kernel) )) scalar057_05)

theorem coefficient_0552_0114 :
    rowColumnCheck integerGrams directData pair0552 114 = true :=
  row_decoded_column integerGrams directData pair0552 pair0114 114 pair_query0114.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0552 pair0114 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0552
    pair0114 8 52 1 48 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0552.permutations pair_query0114.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0552 pair0114 552 114 17 1 5 1 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0552 pair_query0114 holo_map017
    holo_dim1 holo_nums1 entry_holo1_0101 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 1 48 52 76 2 10 6 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0537 ordered_query3268 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0286 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 48 1 52 93 3 1 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0584 ordered_query0119 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0018 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 52 1 48 8 93 3 11 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3485 ordered_query3224 mixed_map093
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 48 1 8 76 2 15 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3532 ordered_query0075 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0421 (by decide +kernel) )) scalar057_04)

theorem coefficient_0552_0180 :
    rowColumnCheck integerGrams directData pair0552 180 = true :=
  row_decoded_column integerGrams directData pair0552 pair0180 180 pair_query0180.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0552 pair0180 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0552
    pair0180 8 52 2 49 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0552.permutations pair_query0180.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0552 pair0180 552 180 17 1 5 2 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0552 pair_query0180 holo_map017
    holo_dim1 holo_nums1 entry_holo1_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 2 49 52 204 2 10 6 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0538 ordered_query3335 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0286 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 49 2 52 221 3 1 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0585 ordered_query0186 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0018 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 52 2 49 8 221 3 11 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3486 ordered_query3291 mixed_map221
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 49 2 8 204 2 15 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3533 ordered_query0142 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0421 (by decide +kernel) )) scalar057_04)

theorem coefficient_0552_0245 :
    rowColumnCheck integerGrams directData pair0552 245 = true :=
  row_decoded_column integerGrams directData pair0552 pair0245 245 pair_query0245.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0552 pair0245 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0552
    pair0245 8 52 3 50 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0552.permutations pair_query0245.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0552 pair0245 552 245 17 1 5 3 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0552 pair_query0245 holo_map017
    holo_dim1 holo_nums1 entry_holo1_0103 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 3 50 52 196 2 10 6 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0539 ordered_query3402 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0286 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 50 3 52 213 3 1 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0586 ordered_query0253 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0018 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 52 3 50 8 213 3 11 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3487 ordered_query3358 mixed_map213
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 50 3 8 196 2 15 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3534 ordered_query0209 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0421 (by decide +kernel) )) scalar057_04)

theorem coefficient_0552_0309 :
    rowColumnCheck integerGrams directData pair0552 309 = true :=
  row_decoded_column integerGrams directData pair0552 pair0309 309 pair_query0309.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0552 pair0309 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0552 pair0309 8 52 4 51 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0552.permutations
    pair_query0309.permutations (row_hnum_of_cached_queries integerGrams directData pair0552 pair0309 552 309 17 1 5 4 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0552
    pair_query0309 holo_map017 holo_dim1 holo_nums1 entry_holo1_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 4 51 52 64 1 20 38 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0540 ordered_query3469 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0838 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 51 4 52 81 2 8 9 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0587 ordered_query0320 mixed_map081
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 4 51 8 81 2 18 19 28 (-1) (-1) (-42773871995809451815868459910)
    (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query3488 ordered_query3425 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0523 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 51 4 8 64 1 28 30 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query3535 ordered_query0276 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1150 (by decide +kernel) )) scalar057_01)

theorem coefficient_0552_0552 :
    rowColumnCheck integerGrams directData pair0552 552 = true :=
  row_decoded_column integerGrams directData pair0552 pair0552 552 pair_query0552.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0552 pair0552 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0552 pair0552 8 52 8 52 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query0552.permutations
    pair_query0552.permutations (row_hnum_of_cached_queries integerGrams directData pair0552 pair0552 552 552 17 1 5 5 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query0552
    pair_query0552 holo_map017 holo_dim1 holo_nums1 entry_holo1_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 8 52 52 0 0 8 52 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query0544 ordered_query3536 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0588 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 52 8 52 17 1 5 5 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query0588 ordered_query0588 First066Data.first066_mixed_map017
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 8 52 8 17 1 15 15 40 1 1 61196694236783576917137692000
    61196694236783576917137692000 IntegerQuarticData.mixed1 ordered_query3492 ordered_query3492 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0615 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 52 8 8 0 0 52 8 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query3536 ordered_query0544
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3492 (by decide +kernel) )) scalar057_06)

theorem coefficient_0552_0779 :
    rowColumnCheck integerGrams directData pair0552 779 = true :=
  row_decoded_column integerGrams directData pair0552 pair0779 779 pair_query0779.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0552 pair0779 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0552 pair0779 8 52 12 53 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0552.permutations
    pair_query0779.permutations (row_hnum_of_cached_queries integerGrams directData pair0552 pair0779 552 779 17 1 5 6 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0552
    pair_query0779 holo_map017 holo_dim1 holo_nums1 entry_holo1_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 12 53 52 4 1 20 38 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130)
    IntegerQuarticData.mixed1 ordered_query0548 ordered_query3603 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0838 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    53 12 52 21 2 8 9 28 1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0589 ordered_query0856 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 12 53 8 21 2 18 19 28 1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query3496
    ordered_query3559 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0523 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 53 12 8 4 1 28 30 40 1 1
    (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query3537 ordered_query0812 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1150
    (by decide +kernel) )) scalar057_01)

theorem coefficient_0552_0990 :
    rowColumnCheck integerGrams directData pair0552 990 = true :=
  row_decoded_column integerGrams directData pair0552 pair0990 990 pair_query0990.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0552 pair0990 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0552
    pair0990 8 52 16 54 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0552.permutations pair_query0990.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0552 pair0990 552 990 17 1 5 7 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0552 pair_query0990 holo_map017
    holo_dim1 holo_nums1 entry_holo1_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 16 54 52 70 2 1 15 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0552 ordered_query3670 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 54 16 52 87 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0590 ordered_query1124 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 52 16 54 8 87 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3500 ordered_query3626 mixed_map087
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 54 16 8 70 2 6 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3538 ordered_query1080 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0178 (by decide +kernel) )) scalar057_04)

theorem coefficient_0552_1320 :
    rowColumnCheck integerGrams directData pair0552 1320 = true :=
  row_decoded_column integerGrams directData pair0552 pair1320 1320 pair_query1320.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0552 pair1320 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0552
    pair1320 8 52 23 55 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0552.permutations pair_query1320.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0552 pair1320 552 1320 17 1 5 8 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0552 pair_query1320 holo_map017
    holo_dim1 holo_nums1 entry_holo1_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 23 55 52 102 2 1 15 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0559 ordered_query3737 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 55 23 52 119 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0591 ordered_query1593 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 52 23 55 8 119 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3507 ordered_query3693 mixed_map119
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 55 23 8 102 2 6 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3539 ordered_query1549 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0178 (by decide +kernel) )) scalar057_04)

theorem coefficient_0552_1601 :
    rowColumnCheck integerGrams directData pair0552 1601 = true :=
  row_decoded_column integerGrams directData pair0552 pair1601 1601 pair_query1601.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0552 pair1601 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0552
    pair1601 8 52 30 56 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0552.permutations pair_query1601.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0552 pair1601 552 1601 17 1 5 9 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0552 pair_query1601 holo_map017
    holo_dim1 holo_nums1 entry_holo1_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 30 56 52 100 2 1 15 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0566 ordered_query3804 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 56
    30 52 117 3 0 1 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0592 ordered_query2062 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 30 56 8 117 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query3514 ordered_query3760 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 56
    30 8 100 2 6 10 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3540 ordered_query2018 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0178 (by decide +kernel) )) scalar057_04)

theorem coefficient_0552_1833 :
    rowColumnCheck integerGrams directData pair0552 1833 = true :=
  row_decoded_column integerGrams directData pair0552 pair1833 1833 pair_query1833.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0552 pair1833 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0552 pair1833 8 52 37 57 0 0 0 0 0 pair_query0552.permutations pair_query1833.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0552 pair1833 552 1833 17 1 5 10 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0552 pair_query1833 holo_map017 holo_dim1 holo_nums1 entry_holo1_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    37 57 52 69 2 1 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0573 ordered_query3871 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0052 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 57 37 52 84 2 1 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0593 ordered_query2531 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 37 57 8 84 2 21 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3521 ordered_query3827
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0598 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 57 37 8 69 2 21 10 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3541 ordered_query2487 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0598 (by decide +kernel) )) scalar065_10)

theorem coefficient_0552_1863 :
    rowColumnCheck integerGrams directData pair0552 1863 = true :=
  row_decoded_column integerGrams directData pair0552 pair1863 1863 pair_query1863.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0552 pair1863 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0552 pair1863 8 52 38 58 0 0 0 0 0 pair_query0552.permutations pair_query1863.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0552 pair1863 552 1863 17 1 5 11 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0552 pair_query1863 holo_map017 holo_dim1 holo_nums1 entry_holo1_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    38 58 52 77 3 1 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0574 ordered_query3938 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0034 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 58 38 52 92 3 1 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0594 ordered_query2598 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 38 58 8 92 3 15 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3522 ordered_query3894 mixed_map092 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0278 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 58 38 8 77 3 15 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3542 ordered_query2554 mixed_map077
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0278 (by decide +kernel) )) scalar065_10)

theorem coefficient_0552_1892 :
    rowColumnCheck integerGrams directData pair0552 1892 = true :=
  row_decoded_column integerGrams directData pair0552 pair1892 1892 pair_query1892.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0552 pair1892 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0552 pair1892 8 52 39 59 0 0 0 0 0 pair_query0552.permutations pair_query1892.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0552 pair1892 552 1892 17 1 5 12 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0552 pair_query1892 holo_map017 holo_dim1 holo_nums1 entry_holo1_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    39 59 52 205 3 1 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0575 ordered_query4005 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0034 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 59 39 52 220 3 1 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0595 ordered_query2665 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 39 59 8 220 3 15 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3523 ordered_query3961 mixed_map220 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0278 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 59 39 8 205 3 15 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3543 ordered_query2621 mixed_map205
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0278 (by decide +kernel) )) scalar065_10)

theorem coefficient_0552_1920 :
    rowColumnCheck integerGrams directData pair0552 1920 = true :=
  row_decoded_column integerGrams directData pair0552 pair1920 1920 pair_query1920.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0552 pair1920 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0552 pair1920 8 52 40 60 0 0 0 0 0 pair_query0552.permutations pair_query1920.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0552 pair1920 552 1920 17 1 5 13 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0552 pair_query1920 holo_map017 holo_dim1 holo_nums1 entry_holo1_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    40 60 52 197 3 1 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0576 ordered_query4072 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0034 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 60 40 52 212 3 1 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0596 ordered_query2732 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 40 60 8 212 3 15 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3524 ordered_query4028 mixed_map212 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0278 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 60 40 8 197 3 15 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3544 ordered_query2688 mixed_map197
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0278 (by decide +kernel) )) scalar065_10)

theorem coefficient_0552_1947 :
    rowColumnCheck integerGrams directData pair0552 1947 = true :=
  row_decoded_column integerGrams directData pair0552 pair1947 1947 pair_query1947.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0552 pair1947 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0552 pair1947 8 52 41 61 0 0 0 0 0 pair_query0552.permutations pair_query1947.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0552 pair1947 552 1947 17 1 5 14 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0552 pair_query1947 holo_map017 holo_dim1 holo_nums1 entry_holo1_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    41 61 52 65 2 8 27 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0577 ordered_query4139 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0251 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 61 41 52 80 2 8 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0597 ordered_query2799 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0251 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 41 61 8 80 2 22 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3525 ordered_query4095
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0635 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 61 41 8 65 2 22 19 28 (-1) (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3545 ordered_query2755 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0635 (by decide +kernel) )) scalar065_10)

theorem coefficient_0552_1973 :
    rowColumnCheck integerGrams directData pair0552 1973 = true :=
  row_decoded_column integerGrams directData pair0552 pair1973 1973 pair_query1973.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0552 pair1973 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0552 pair1973 8 52 42 62 0 0 0 0 0 pair_query0552.permutations pair_query1973.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0552 pair1973 552 1973 17 1 5 15 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0552 pair_query1973 holo_map017 holo_dim1 holo_nums1 entry_holo1_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    42 62 52 1 1 5 35 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0578 ordered_query4206 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0235 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 62 42 52 16 1 5 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0598 ordered_query2866 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0235 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 42 62 8 16 1 25 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3526 ordered_query4162
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 62 42 8 1 1 25 15 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3546 ordered_query2822 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1015 (by decide +kernel) )) scalar065_10)

theorem coefficient_0552_1998 :
    rowColumnCheck integerGrams directData pair0552 1998 = true :=
  row_decoded_column integerGrams directData pair0552 pair1998 1998 pair_query1998.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0552 pair1998 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0552 pair1998 8 52 43 63 0 0 0 0 0 pair_query0552.permutations pair_query1998.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0552 pair1998 552 1998 17 1 5 16 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0552 pair_query1998 holo_map017 holo_dim1 holo_nums1 entry_holo1_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    43 63 52 5 2 8 27 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0579 ordered_query4273 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0251 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 63 43 52 20 2 8 27 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0599 ordered_query2933 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0251 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 43 63 8 20 2 22 19 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3527 ordered_query4229
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0635 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 63 43 8 5 2 22 19 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3547 ordered_query2889 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0635 (by decide +kernel) )) scalar065_10)

theorem coefficient_0552_2022 :
    rowColumnCheck integerGrams directData pair0552 2022 = true :=
  row_decoded_column integerGrams directData pair0552 pair2022 2022 pair_query2022.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0552 pair2022 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0552 pair2022 8 52 44 64 0 0 0 0 0 pair_query0552.permutations pair_query2022.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0552 pair2022 552 2022 17 1 5 17 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0552 pair_query2022 holo_map017 holo_dim1 holo_nums1 entry_holo1_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    44 64 52 71 3 0 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0580 ordered_query4340 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 64 44 52 86 3 0 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0600 ordered_query3000 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 44 64 8 86 3 14 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3528 ordered_query4296
    First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 64 44 8 71 3 14 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3548 ordered_query2956 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0552_2045 :
    rowColumnCheck integerGrams directData pair0552 2045 = true :=
  row_decoded_column integerGrams directData pair0552 pair2045 2045 pair_query2045.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0552 pair2045 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0552 pair2045 8 52 45 65 0 0 0 0 0 pair_query0552.permutations pair_query2045.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0552 pair2045 552 2045 17 1 5 18 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0552 pair_query2045 holo_map017 holo_dim1 holo_nums1 entry_holo1_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    45 65 52 103 3 0 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0581 ordered_query4407 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 65 45 52 118 3 0 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0601 ordered_query3067 First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 45 65 8 118 3 14 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3529 ordered_query4363
    First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 65 45 8 103 3 14 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3549 ordered_query3023 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0552_2067 :
    rowColumnCheck integerGrams directData pair0552 2067 = true :=
  row_decoded_column integerGrams directData pair0552 pair2067 2067 pair_query2067.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0552 pair2067 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0552 pair2067 8 52 46 66 0 0 0 0 0 pair_query0552.permutations pair_query2067.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0552 pair2067 552 2067 17 1 5 19 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0552 pair_query2067 holo_map017 holo_dim1 holo_nums1 entry_holo1_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    46 66 52 101 3 0 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0582 ordered_query4474 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 66 46 52 116 3 0 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0602 ordered_query3134 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 46 66 8 116 3 14 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3530 ordered_query4430
    First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 66 46 8 101 3 14 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3550 ordered_query3090 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0553_0051 :
    rowColumnCheck integerGrams directData pair0553 51 = true :=
  row_decoded_column integerGrams directData pair0553 pair0051 51 pair_query0051.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0553 pair0051 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0553 pair0051 8 53 0 51 0 0 0 0 0 pair_query0553.permutations pair_query0051.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0553 pair0051 553 51 21 2 8 0 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0553 pair_query0051 holo_map021 holo_dim2 holo_nums2 entry_holo2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 0 51
    53 68 1 10 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0536 ordered_query3470 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0428 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 51 0 53 81 2 8 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0587 ordered_query0053 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 0 51 8 81 2 17 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3551 ordered_query3425 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0495 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 51 0 8 68 1 38 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3602 ordered_query0008 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1520 (by decide +kernel) )) scalar065_10)

theorem coefficient_0553_0305 :
    rowColumnCheck integerGrams directData pair0553 305 = true :=
  row_decoded_column integerGrams directData pair0553 pair0305 305 pair_query0305.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0553 pair0305 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0553 pair0305 8 53 4 47 0 0 0 0 0 pair_query0553.permutations pair_query0305.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0553 pair0305 553 305 21 2 8 1 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0553 pair_query0305 holo_map021 holo_dim2 holo_nums2 entry_holo2_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 4 47
    53 64 1 20 8 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0540 ordered_query3202 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0808 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 47 4 53 85 2 1 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0583 ordered_query0321 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0036 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 53 4 47 8 85 2 19 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3555 ordered_query3157 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0542 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 47 4 8 64 1 18 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3598 ordered_query0276 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0750 (by decide +kernel) )) scalar065_10)

theorem coefficient_0553_0368 :
    rowColumnCheck integerGrams directData pair0553 368 = true :=
  row_decoded_column integerGrams directData pair0553 pair0368 368 pair_query0368.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0553 pair0368 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0553 pair0368 8 53 5 48 0 0 0 0 0 pair_query0553.permutations pair_query0368.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0553 pair0368 553 368 21 2 8 2 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0553 pair_query0368 holo_map021 holo_dim2 holo_nums2 entry_holo2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 5 48
    53 72 2 20 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0541 ordered_query3269 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0566 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 48 5 53 93 3 1 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0584 ordered_query0388 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0023 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 53 5 48 8 93 3 13 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3556 ordered_query3224 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 48 5 8 72 2 15 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3599 ordered_query0343 mixed_map072 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0445 (by decide +kernel) )) scalar065_10)

theorem coefficient_0553_0430 :
    rowColumnCheck integerGrams directData pair0553 430 = true :=
  row_decoded_column integerGrams directData pair0553 pair0430 430 pair_query0430.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0553 pair0430 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0553 pair0430 8 53 6 49 0 0 0 0 0 pair_query0553.permutations pair_query0430.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0553 pair0430 553 430 21 2 8 3 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0553 pair_query0430 holo_map021 holo_dim2 holo_nums2 entry_holo2_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 6 49
    53 200 2 20 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0542 ordered_query3336 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0566 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 49 6 53 221 3 1 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0585 ordered_query0455 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 6 49 8 221 3 13 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3557 ordered_query3291 mixed_map221 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 49 6 8 200 2 15 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3600 ordered_query0410 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0445 (by decide +kernel) )) scalar065_10)

theorem coefficient_0553_0491 :
    rowColumnCheck integerGrams directData pair0553 491 = true :=
  row_decoded_column integerGrams directData pair0553 pair0491 491 pair_query0491.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0553 pair0491 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0553 pair0491 8 53 7 50 0 0 0 0 0 pair_query0553.permutations pair_query0491.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0553 pair0491 553 491 21 2 8 4 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0553 pair_query0491 holo_map021 holo_dim2 holo_nums2 entry_holo2_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 7 50
    53 192 2 20 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0543 ordered_query3403 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0566 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 50 7 53 213 3 1 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0586 ordered_query0522 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 7 50 8 213 3 13 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3558 ordered_query3358 mixed_map213 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 50 7 8 192 2 15 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3601 ordered_query0477 mixed_map192
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0445 (by decide +kernel) )) scalar065_10)

theorem coefficient_0553_0553 :
    rowColumnCheck integerGrams directData pair0553 553 = true :=
  row_decoded_column integerGrams directData pair0553 pair0553 553 pair_query0553.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0553 pair0553 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0553 pair0553 8 53 8 53 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0553.permutations
    pair_query0553.permutations (row_hnum_of_cached_queries integerGrams directData pair0553 pair0553 553 553 21 2 8 8 14 1 1 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0553
    pair_query0553 holo_map021 holo_dim2 holo_nums2 entry_holo2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 8 53 53 0 0 8 53 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0544 ordered_query3604 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0589 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 53 8 53 21 2 8 8 28 1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0589 ordered_query0589 mixed_map021 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 8 53 8 21 2 19 19 28 1 1 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query3559 ordered_query3559 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0551 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53
    53 8 8 0 0 53 8 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query3604 ordered_query0544 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3559 (by decide +kernel) )) scalar047_03)

theorem coefficient_0553_0778 :
    rowColumnCheck integerGrams directData pair0553 778 = true :=
  row_decoded_column integerGrams directData pair0553 pair0778 778 pair_query0778.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0553 pair0778 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0553 pair0778 8 53 12 52 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0553.permutations
    pair_query0778.permutations (row_hnum_of_cached_queries integerGrams directData pair0553 pair0778 553 778 21 2 8 9 14 1 1 (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2 pair_query0553
    pair_query0778 holo_map021 holo_dim2 holo_nums2 entry_holo2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 12 52 53 4 1 20 28 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325)
    IntegerQuarticData.mixed1 ordered_query0548 ordered_query3537 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0828 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    52 12 53 17 1 5 6 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0588 ordered_query0857 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 12 52 8 17 1 16 15 40 1 1 56544334180757666293273558335 56544334180757666293273558335
    IntegerQuarticData.mixed1 ordered_query3563 ordered_query3492 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0655 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 53 52 12 8 4 1 38 30 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query3603 ordered_query0812 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1550 (by decide +kernel) )) scalar030_02)

theorem coefficient_0553_1184 :
    rowColumnCheck integerGrams directData pair0553 1184 = true :=
  row_decoded_column integerGrams directData pair0553 pair1184 1184 pair_query1184.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0553 pair1184 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0553 pair1184 8 53 20 54 0 0 0 0 0 pair_query0553.permutations pair_query1184.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0553 pair1184 553 1184 21 2 8 5 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0553 pair_query1184 holo_map021 holo_dim2 holo_nums2 entry_holo2_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 20
    54 53 66 2 8 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0556 ordered_query3671 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0239 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 54 20 53 87 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0590 ordered_query1393 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 20 54 8 87 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3571 ordered_query3626 mixed_map087 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 54 20 8 66 2 6 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3605 ordered_query1348 mixed_map066
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0187 (by decide +kernel) )) scalar065_10)

theorem coefficient_0553_1486 :
    rowColumnCheck integerGrams directData pair0553 1486 = true :=
  row_decoded_column integerGrams directData pair0553 pair1486 1486 pair_query1486.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0553 pair1486 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0553 pair1486 8 53 27 55 0 0 0 0 0 pair_query0553.permutations pair_query1486.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0553 pair1486 553 1486 21 2 8 6 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0553 pair_query1486 holo_map021 holo_dim2 holo_nums2 entry_holo2_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 27
    55 53 98 2 8 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0563 ordered_query3738 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0239 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 55 27 53 119 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0591 ordered_query1862 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 27 55 8 119 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3578 ordered_query3693 mixed_map119 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 55 27 8 98 2 6 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3606 ordered_query1817 mixed_map098
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0187 (by decide +kernel) )) scalar065_10)

theorem coefficient_0553_1739 :
    rowColumnCheck integerGrams directData pair0553 1739 = true :=
  row_decoded_column integerGrams directData pair0553 pair1739 1739 pair_query1739.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0553 pair1739 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0553 pair1739 8 53 34 56 0 0 0 0 0 pair_query0553.permutations pair_query1739.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0553 pair1739 553 1739 21 2 8 7 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0553 pair_query1739 holo_map021 holo_dim2 holo_nums2 entry_holo2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 34
    56 53 96 2 8 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0570 ordered_query3805 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0239 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 56 34 53 117 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0592 ordered_query2331 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 34 56 8 117 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3585 ordered_query3760
    First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 56 34 8 96 2 6 19 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3607 ordered_query2286 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0187 (by decide +kernel) )) scalar065_10)

theorem coefficient_0553_1837 :
    rowColumnCheck integerGrams directData pair0553 1837 = true :=
  row_decoded_column integerGrams directData pair0553 pair1837 1837 pair_query1837.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0553 pair1837 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0553 pair1837 8 53 37 61 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query0553.permutations
    pair_query1837.permutations (row_hnum_of_cached_queries integerGrams directData pair0553 pair1837 553 1837 21 2 8 10 14 1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0553
    pair_query1837 holo_map021 holo_dim2 holo_nums2 entry_holo2_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 37 61 53 69 2 1 26 28 1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query0573 ordered_query4140 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    61 37 53 80 2 8 24 28 (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0597 ordered_query2532 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 37 61 8 80 2 21 19 28 (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query3588 ordered_query4095 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0607 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 53 61 37 8 69 2 23 10 28 (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query3612 ordered_query2487 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0654 (by decide +kernel) )) scalar047_00)

theorem coefficient_0553_1943 :
    rowColumnCheck integerGrams directData pair0553 1943 = true :=
  row_decoded_column integerGrams directData pair0553 pair1943 1943 pair_query1943.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0553 pair1943 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0553
    pair1943 8 53 41 57 (-181455657647865285794310501300) 34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675 pair_query0553.permutations pair_query1943.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0553 pair1943 553 1943 21 2 8 11 14 1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0553 pair_query1943 holo_map021
    holo_dim2 holo_nums2 entry_holo2_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 41 57 53 65 2 8 24 28 (-1) 1 (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
    ordered_query0577 ordered_query3872 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 57 41 53 84 2 1 26 28 1 1
    8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0593 ordered_query2800 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 41 57 8 84 2 23 10 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query3592
    ordered_query3827 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0654 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 57 41 8 65 2 21 19 28
    1 (-1) (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query3608 ordered_query2755 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0607
    (by decide +kernel) )) scalar030_01)

theorem coefficient_0553_1974 :
    rowColumnCheck integerGrams directData pair0553 1974 = true :=
  row_decoded_column integerGrams directData pair0553 pair1974 1974 pair_query1974.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0553 pair1974 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0553 pair1974 8 53 42 63 0 0 0 0 0 pair_query0553.permutations pair_query1974.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0553 pair1974 553 1974 21 2 8 12 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0553 pair_query1974 holo_map021 holo_dim2 holo_nums2 entry_holo2_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    42 63 53 1 1 5 36 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0578 ordered_query4274 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0236 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 63 42 53 20 2 8 26 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0599 ordered_query2867 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0250 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 42 63 8 20 2 23 19 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3593 ordered_query4229
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0663 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 63 42 8 1 1 26 15 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3614 ordered_query2822 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1055 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
