import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CoverQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared

/-! Exact inverse-map coverage for the final first-coordinate branch. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates

open Quartic Quartic.Generated DirectBlockAssembly
open Quartic.Generated.FiniteRowCertificates
open Quartic.Generated.FiniteRowCertificates.First066Data

private theorem cover_code024 : directData.orderedXor 66 24 = 26 := by
  decide +kernel

private theorem cover_location024 :
    (directData.mixedLocations.toList[4446]?).map SignedLocation.localIndex = some 13 := by
  decide +kernel

private theorem cover_number024 :
    directData.mixedMaps[26]!.pairNumbers[13]! = 4446 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c024 : checkMixedCover directData (66,24) = true := by
  apply mixed_cover_of_queries directData (66,24) 26 3 13 18 4446
  · exact cover_code024
  · apply location_index_of_list_query
    exact cover_location024
  · exact first066_mixed_map026
  · exact first066_mixed_dim3
  · exact cover_number024
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code025 : directData.orderedXor 66 25 = 154 := by
  decide +kernel

private theorem cover_location025 :
    (directData.mixedLocations.toList[4447]?).map SignedLocation.localIndex = some 13 := by
  decide +kernel

private theorem cover_number025 :
    directData.mixedMaps[154]!.pairNumbers[13]! = 4447 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c025 : checkMixedCover directData (66,25) = true := by
  apply mixed_cover_of_queries directData (66,25) 154 3 13 18 4447
  · exact cover_code025
  · apply location_index_of_list_query
    exact cover_location025
  · exact first066_mixed_map154
  · exact first066_mixed_dim3
  · exact cover_number025
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code026 : directData.orderedXor 66 26 = 146 := by
  decide +kernel

private theorem cover_location026 :
    (directData.mixedLocations.toList[4448]?).map SignedLocation.localIndex = some 13 := by
  decide +kernel

private theorem cover_number026 :
    directData.mixedMaps[146]!.pairNumbers[13]! = 4448 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c026 : checkMixedCover directData (66,26) = true := by
  apply mixed_cover_of_queries directData (66,26) 146 3 13 18 4448
  · exact cover_code026
  · apply location_index_of_list_query
    exact cover_location026
  · exact first066_mixed_map146
  · exact first066_mixed_dim3
  · exact cover_number026
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code027 : directData.orderedXor 66 27 = 22 := by
  decide +kernel

private theorem cover_location027 :
    (directData.mixedLocations.toList[4449]?).map SignedLocation.localIndex = some 13 := by
  decide +kernel

private theorem cover_number027 :
    directData.mixedMaps[22]!.pairNumbers[13]! = 4449 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c027 : checkMixedCover directData (66,27) = true := by
  apply mixed_cover_of_queries directData (66,27) 22 3 13 18 4449
  · exact cover_code027
  · apply location_index_of_list_query
    exact cover_location027
  · exact first066_mixed_map022
  · exact first066_mixed_dim3
  · exact cover_number027
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code028 : directData.orderedXor 66 28 = 86 := by
  decide +kernel

private theorem cover_location028 :
    (directData.mixedLocations.toList[4450]?).map SignedLocation.localIndex = some 13 := by
  decide +kernel

private theorem cover_number028 :
    directData.mixedMaps[86]!.pairNumbers[13]! = 4450 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c028 : checkMixedCover directData (66,28) = true := by
  apply mixed_cover_of_queries directData (66,28) 86 3 13 18 4450
  · exact cover_code028
  · apply location_index_of_list_query
    exact cover_location028
  · exact first066_mixed_map086
  · exact first066_mixed_dim3
  · exact cover_number028
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code029 : directData.orderedXor 66 29 = 82 := by
  decide +kernel

private theorem cover_location029 :
    (directData.mixedLocations.toList[4451]?).map SignedLocation.localIndex = some 13 := by
  decide +kernel

private theorem cover_number029 :
    directData.mixedMaps[82]!.pairNumbers[13]! = 4451 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c029 : checkMixedCover directData (66,29) = true := by
  apply mixed_cover_of_queries directData (66,29) 82 3 13 18 4451
  · exact cover_code029
  · apply location_index_of_list_query
    exact cover_location029
  · exact first066_mixed_map082
  · exact first066_mixed_dim3
  · exact cover_number029
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code030 : directData.orderedXor 66 30 = 16 := by
  decide +kernel

private theorem cover_location030 :
    (directData.mixedLocations.toList[4452]?).map SignedLocation.localIndex = some 19 := by
  decide +kernel

private theorem cover_number030 :
    directData.mixedMaps[16]!.pairNumbers[19]! = 4452 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c030 : checkMixedCover directData (66,30) = true := by
  apply mixed_cover_of_queries directData (66,30) 16 1 19 40 4452
  · exact cover_code030
  · apply location_index_of_list_query
    exact cover_location030
  · exact first066_mixed_map016
  · exact first066_mixed_dim1
  · exact cover_number030
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code031 : directData.orderedXor 66 31 = 24 := by
  decide +kernel

private theorem cover_location031 :
    (directData.mixedLocations.toList[4453]?).map SignedLocation.localIndex = some 16 := by
  decide +kernel

private theorem cover_number031 :
    directData.mixedMaps[24]!.pairNumbers[16]! = 4453 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c031 : checkMixedCover directData (66,31) = true := by
  apply mixed_cover_of_queries directData (66,31) 24 2 16 28 4453
  · exact cover_code031
  · apply location_index_of_list_query
    exact cover_location031
  · exact first066_mixed_map024
  · exact first066_mixed_dim2
  · exact cover_number031
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code032 : directData.orderedXor 66 32 = 152 := by
  decide +kernel

private theorem cover_location032 :
    (directData.mixedLocations.toList[4454]?).map SignedLocation.localIndex = some 16 := by
  decide +kernel

private theorem cover_number032 :
    directData.mixedMaps[152]!.pairNumbers[16]! = 4454 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c032 : checkMixedCover directData (66,32) = true := by
  apply mixed_cover_of_queries directData (66,32) 152 2 16 28 4454
  · exact cover_code032
  · apply location_index_of_list_query
    exact cover_location032
  · exact first066_mixed_map152
  · exact first066_mixed_dim2
  · exact cover_number032
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code033 : directData.orderedXor 66 33 = 144 := by
  decide +kernel

private theorem cover_location033 :
    (directData.mixedLocations.toList[4455]?).map SignedLocation.localIndex = some 16 := by
  decide +kernel

private theorem cover_number033 :
    directData.mixedMaps[144]!.pairNumbers[16]! = 4455 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c033 : checkMixedCover directData (66,33) = true := by
  apply mixed_cover_of_queries directData (66,33) 144 2 16 28 4455
  · exact cover_code033
  · apply location_index_of_list_query
    exact cover_location033
  · exact first066_mixed_map144
  · exact first066_mixed_dim2
  · exact cover_number033
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code034 : directData.orderedXor 66 34 = 20 := by
  decide +kernel

private theorem cover_location034 :
    (directData.mixedLocations.toList[4456]?).map SignedLocation.localIndex = some 16 := by
  decide +kernel

private theorem cover_number034 :
    directData.mixedMaps[20]!.pairNumbers[16]! = 4456 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c034 : checkMixedCover directData (66,34) = true := by
  apply mixed_cover_of_queries directData (66,34) 20 2 16 28 4456
  · exact cover_code034
  · apply location_index_of_list_query
    exact cover_location034
  · exact first066_mixed_map020
  · exact first066_mixed_dim2
  · exact cover_number034
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code035 : directData.orderedXor 66 35 = 84 := by
  decide +kernel

private theorem cover_location035 :
    (directData.mixedLocations.toList[4457]?).map SignedLocation.localIndex = some 16 := by
  decide +kernel

private theorem cover_number035 :
    directData.mixedMaps[84]!.pairNumbers[16]! = 4457 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c035 : checkMixedCover directData (66,35) = true := by
  apply mixed_cover_of_queries directData (66,35) 84 2 16 28 4457
  · exact cover_code035
  · apply location_index_of_list_query
    exact cover_location035
  · exact first066_mixed_map084
  · exact first066_mixed_dim2
  · exact cover_number035
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end PauliDirectGramDraft.FiniteBlockCertificates
