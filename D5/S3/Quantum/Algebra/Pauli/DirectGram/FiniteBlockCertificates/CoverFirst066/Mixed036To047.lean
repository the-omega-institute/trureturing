import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CoverQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared

/-! Exact inverse-map coverage for the final first-coordinate branch. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates

open Quartic Quartic.Generated DirectBlockAssembly
open Quartic.Generated.FiniteRowCertificates
open Quartic.Generated.FiniteRowCertificates.First066Data

private theorem cover_code036 : directData.orderedXor 66 36 = 80 := by
  decide +kernel

private theorem cover_location036 :
    (directData.mixedLocations.toList[4458]?).map SignedLocation.localIndex = some 16 := by
  decide +kernel

private theorem cover_number036 :
    directData.mixedMaps[80]!.pairNumbers[16]! = 4458 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c036 : checkMixedCover directData (66,36) = true := by
  apply mixed_cover_of_queries directData (66,36) 80 2 16 28 4458
  · exact cover_code036
  · apply location_index_of_list_query
    exact cover_location036
  · exact first066_mixed_map080
  · exact first066_mixed_dim2
  · exact cover_number036
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code037 : directData.orderedXor 66 37 = 49 := by
  decide +kernel

private theorem cover_location037 :
    (directData.mixedLocations.toList[4459]?).map SignedLocation.localIndex = some 25 := by
  decide +kernel

private theorem cover_number037 :
    directData.mixedMaps[49]!.pairNumbers[25]! = 4459 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c037 : checkMixedCover directData (66,37) = true := by
  apply mixed_cover_of_queries directData (66,37) 49 2 25 28 4459
  · exact cover_code037
  · apply location_index_of_list_query
    exact cover_location037
  · exact first066_mixed_map049
  · exact first066_mixed_dim2
  · exact cover_number037
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code038 : directData.orderedXor 66 38 = 57 := by
  decide +kernel

private theorem cover_location038 :
    (directData.mixedLocations.toList[4460]?).map SignedLocation.localIndex = some 17 := by
  decide +kernel

private theorem cover_number038 :
    directData.mixedMaps[57]!.pairNumbers[17]! = 4460 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c038 : checkMixedCover directData (66,38) = true := by
  apply mixed_cover_of_queries directData (66,38) 57 3 17 18 4460
  · exact cover_code038
  · apply location_index_of_list_query
    exact cover_location038
  · exact first066_mixed_map057
  · exact first066_mixed_dim3
  · exact cover_number038
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code039 : directData.orderedXor 66 39 = 185 := by
  decide +kernel

private theorem cover_location039 :
    (directData.mixedLocations.toList[4461]?).map SignedLocation.localIndex = some 17 := by
  decide +kernel

private theorem cover_number039 :
    directData.mixedMaps[185]!.pairNumbers[17]! = 4461 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c039 : checkMixedCover directData (66,39) = true := by
  apply mixed_cover_of_queries directData (66,39) 185 3 17 18 4461
  · exact cover_code039
  · apply location_index_of_list_query
    exact cover_location039
  · exact first066_mixed_map185
  · exact first066_mixed_dim3
  · exact cover_number039
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code040 : directData.orderedXor 66 40 = 177 := by
  decide +kernel

private theorem cover_location040 :
    (directData.mixedLocations.toList[4462]?).map SignedLocation.localIndex = some 17 := by
  decide +kernel

private theorem cover_number040 :
    directData.mixedMaps[177]!.pairNumbers[17]! = 4462 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c040 : checkMixedCover directData (66,40) = true := by
  apply mixed_cover_of_queries directData (66,40) 177 3 17 18 4462
  · exact cover_code040
  · apply location_index_of_list_query
    exact cover_location040
  · exact first066_mixed_map177
  · exact first066_mixed_dim3
  · exact cover_number040
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code041 : directData.orderedXor 66 41 = 53 := by
  decide +kernel

private theorem cover_location041 :
    (directData.mixedLocations.toList[4463]?).map SignedLocation.localIndex = some 17 := by
  decide +kernel

private theorem cover_number041 :
    directData.mixedMaps[53]!.pairNumbers[17]! = 4463 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c041 : checkMixedCover directData (66,41) = true := by
  apply mixed_cover_of_queries directData (66,41) 53 3 17 18 4463
  · exact cover_code041
  · apply location_index_of_list_query
    exact cover_location041
  · exact first066_mixed_map053
  · exact first066_mixed_dim3
  · exact cover_number041
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code042 : directData.orderedXor 66 42 = 117 := by
  decide +kernel

private theorem cover_location042 :
    (directData.mixedLocations.toList[4464]?).map SignedLocation.localIndex = some 17 := by
  decide +kernel

private theorem cover_number042 :
    directData.mixedMaps[117]!.pairNumbers[17]! = 4464 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c042 : checkMixedCover directData (66,42) = true := by
  apply mixed_cover_of_queries directData (66,42) 117 3 17 18 4464
  · exact cover_code042
  · apply location_index_of_list_query
    exact cover_location042
  · exact first066_mixed_map117
  · exact first066_mixed_dim3
  · exact cover_number042
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code043 : directData.orderedXor 66 43 = 113 := by
  decide +kernel

private theorem cover_location043 :
    (directData.mixedLocations.toList[4465]?).map SignedLocation.localIndex = some 17 := by
  decide +kernel

private theorem cover_number043 :
    directData.mixedMaps[113]!.pairNumbers[17]! = 4465 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c043 : checkMixedCover directData (66,43) = true := by
  apply mixed_cover_of_queries directData (66,43) 113 3 17 18 4465
  · exact cover_code043
  · apply location_index_of_list_query
    exact cover_location043
  · exact first066_mixed_map113
  · exact first066_mixed_dim3
  · exact cover_number043
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code044 : directData.orderedXor 66 44 = 51 := by
  decide +kernel

private theorem cover_location044 :
    (directData.mixedLocations.toList[4466]?).map SignedLocation.localIndex = some 27 := by
  decide +kernel

private theorem cover_number044 :
    directData.mixedMaps[51]!.pairNumbers[27]! = 4466 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c044 : checkMixedCover directData (66,44) = true := by
  apply mixed_cover_of_queries directData (66,44) 51 2 27 28 4466
  · exact cover_code044
  · apply location_index_of_list_query
    exact cover_location044
  · exact first066_mixed_map051
  · exact first066_mixed_dim2
  · exact cover_number044
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code045 : directData.orderedXor 66 45 = 19 := by
  decide +kernel

private theorem cover_location045 :
    (directData.mixedLocations.toList[4467]?).map SignedLocation.localIndex = some 27 := by
  decide +kernel

private theorem cover_number045 :
    directData.mixedMaps[19]!.pairNumbers[27]! = 4467 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c045 : checkMixedCover directData (66,45) = true := by
  apply mixed_cover_of_queries directData (66,45) 19 2 27 28 4467
  · exact cover_code045
  · apply location_index_of_list_query
    exact cover_location045
  · exact first066_mixed_map019
  · exact first066_mixed_dim2
  · exact cover_number045
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code046 : directData.orderedXor 66 46 = 17 := by
  decide +kernel

private theorem cover_location046 :
    (directData.mixedLocations.toList[4468]?).map SignedLocation.localIndex = some 39 := by
  decide +kernel

private theorem cover_number046 :
    directData.mixedMaps[17]!.pairNumbers[39]! = 4468 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c046 : checkMixedCover directData (66,46) = true := by
  apply mixed_cover_of_queries directData (66,46) 17 1 39 40 4468
  · exact cover_code046
  · apply location_index_of_list_query
    exact cover_location046
  · exact first066_mixed_map017
  · exact first066_mixed_dim1
  · exact cover_number046
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code047 : directData.orderedXor 66 47 = 33 := by
  decide +kernel

private theorem cover_location047 :
    (directData.mixedLocations.toList[4469]?).map SignedLocation.localIndex = some 25 := by
  decide +kernel

private theorem cover_number047 :
    directData.mixedMaps[33]!.pairNumbers[25]! = 4469 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c047 : checkMixedCover directData (66,47) = true := by
  apply mixed_cover_of_queries directData (66,47) 33 2 25 28 4469
  · exact cover_code047
  · apply location_index_of_list_query
    exact cover_location047
  · exact first066_mixed_map033
  · exact first066_mixed_dim2
  · exact cover_number047
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end PauliDirectGramDraft.FiniteBlockCertificates
