import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CoverQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared

/-! Exact inverse-map coverage for the final first-coordinate branch. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates

open Quartic Quartic.Generated DirectBlockAssembly
open Quartic.Generated.FiniteRowCertificates
open Quartic.Generated.FiniteRowCertificates.First066Data

private theorem cover_code048 : directData.orderedXor 66 48 = 41 := by
  decide +kernel

private theorem cover_location048 :
    (directData.mixedLocations.toList[4470]?).map SignedLocation.localIndex = some 17 := by
  decide +kernel

private theorem cover_number048 :
    directData.mixedMaps[41]!.pairNumbers[17]! = 4470 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c048 : checkMixedCover directData (66,48) = true := by
  apply mixed_cover_of_queries directData (66,48) 41 3 17 18 4470
  · exact cover_code048
  · apply location_index_of_list_query
    exact cover_location048
  · exact first066_mixed_map041
  · exact first066_mixed_dim3
  · exact cover_number048
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code049 : directData.orderedXor 66 49 = 169 := by
  decide +kernel

private theorem cover_location049 :
    (directData.mixedLocations.toList[4471]?).map SignedLocation.localIndex = some 17 := by
  decide +kernel

private theorem cover_number049 :
    directData.mixedMaps[169]!.pairNumbers[17]! = 4471 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c049 : checkMixedCover directData (66,49) = true := by
  apply mixed_cover_of_queries directData (66,49) 169 3 17 18 4471
  · exact cover_code049
  · apply location_index_of_list_query
    exact cover_location049
  · exact first066_mixed_map169
  · exact first066_mixed_dim3
  · exact cover_number049
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code050 : directData.orderedXor 66 50 = 161 := by
  decide +kernel

private theorem cover_location050 :
    (directData.mixedLocations.toList[4472]?).map SignedLocation.localIndex = some 17 := by
  decide +kernel

private theorem cover_number050 :
    directData.mixedMaps[161]!.pairNumbers[17]! = 4472 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c050 : checkMixedCover directData (66,50) = true := by
  apply mixed_cover_of_queries directData (66,50) 161 3 17 18 4472
  · exact cover_code050
  · apply location_index_of_list_query
    exact cover_location050
  · exact first066_mixed_map161
  · exact first066_mixed_dim3
  · exact cover_number050
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code051 : directData.orderedXor 66 51 = 37 := by
  decide +kernel

private theorem cover_location051 :
    (directData.mixedLocations.toList[4473]?).map SignedLocation.localIndex = some 17 := by
  decide +kernel

private theorem cover_number051 :
    directData.mixedMaps[37]!.pairNumbers[17]! = 4473 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c051 : checkMixedCover directData (66,51) = true := by
  apply mixed_cover_of_queries directData (66,51) 37 3 17 18 4473
  · exact cover_code051
  · apply location_index_of_list_query
    exact cover_location051
  · exact first066_mixed_map037
  · exact first066_mixed_dim3
  · exact cover_number051
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code052 : directData.orderedXor 66 52 = 101 := by
  decide +kernel

private theorem cover_location052 :
    (directData.mixedLocations.toList[4474]?).map SignedLocation.localIndex = some 17 := by
  decide +kernel

private theorem cover_number052 :
    directData.mixedMaps[101]!.pairNumbers[17]! = 4474 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c052 : checkMixedCover directData (66,52) = true := by
  apply mixed_cover_of_queries directData (66,52) 101 3 17 18 4474
  · exact cover_code052
  · apply location_index_of_list_query
    exact cover_location052
  · exact first066_mixed_map101
  · exact first066_mixed_dim3
  · exact cover_number052
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code053 : directData.orderedXor 66 53 = 97 := by
  decide +kernel

private theorem cover_location053 :
    (directData.mixedLocations.toList[4475]?).map SignedLocation.localIndex = some 17 := by
  decide +kernel

private theorem cover_number053 :
    directData.mixedMaps[97]!.pairNumbers[17]! = 4475 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c053 : checkMixedCover directData (66,53) = true := by
  apply mixed_cover_of_queries directData (66,53) 97 3 17 18 4475
  · exact cover_code053
  · apply location_index_of_list_query
    exact cover_location053
  · exact first066_mixed_map097
  · exact first066_mixed_dim3
  · exact cover_number053
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code054 : directData.orderedXor 66 54 = 35 := by
  decide +kernel

private theorem cover_location054 :
    (directData.mixedLocations.toList[4476]?).map SignedLocation.localIndex = some 27 := by
  decide +kernel

private theorem cover_number054 :
    directData.mixedMaps[35]!.pairNumbers[27]! = 4476 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c054 : checkMixedCover directData (66,54) = true := by
  apply mixed_cover_of_queries directData (66,54) 35 2 27 28 4476
  · exact cover_code054
  · apply location_index_of_list_query
    exact cover_location054
  · exact first066_mixed_map035
  · exact first066_mixed_dim2
  · exact cover_number054
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code055 : directData.orderedXor 66 55 = 3 := by
  decide +kernel

private theorem cover_location055 :
    (directData.mixedLocations.toList[4477]?).map SignedLocation.localIndex = some 27 := by
  decide +kernel

private theorem cover_number055 :
    directData.mixedMaps[3]!.pairNumbers[27]! = 4477 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c055 : checkMixedCover directData (66,55) = true := by
  apply mixed_cover_of_queries directData (66,55) 3 2 27 28 4477
  · exact cover_code055
  · apply location_index_of_list_query
    exact cover_location055
  · exact first066_mixed_map003
  · exact first066_mixed_dim2
  · exact cover_number055
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code056 : directData.orderedXor 66 56 = 1 := by
  decide +kernel

private theorem cover_location056 :
    (directData.mixedLocations.toList[4478]?).map SignedLocation.localIndex = some 39 := by
  decide +kernel

private theorem cover_number056 :
    directData.mixedMaps[1]!.pairNumbers[39]! = 4478 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c056 : checkMixedCover directData (66,56) = true := by
  apply mixed_cover_of_queries directData (66,56) 1 1 39 40 4478
  · exact cover_code056
  · apply location_index_of_list_query
    exact cover_location056
  · exact first066_mixed_map001
  · exact first066_mixed_dim1
  · exact cover_number056
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code057 : directData.orderedXor 66 57 = 32 := by
  decide +kernel

private theorem cover_location057 :
    (directData.mixedLocations.toList[4479]?).map SignedLocation.localIndex = some 19 := by
  decide +kernel

private theorem cover_number057 :
    directData.mixedMaps[32]!.pairNumbers[19]! = 4479 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c057 : checkMixedCover directData (66,57) = true := by
  apply mixed_cover_of_queries directData (66,57) 32 1 19 40 4479
  · exact cover_code057
  · apply location_index_of_list_query
    exact cover_location057
  · exact first066_mixed_map032
  · exact first066_mixed_dim1
  · exact cover_number057
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code058 : directData.orderedXor 66 58 = 40 := by
  decide +kernel

private theorem cover_location058 :
    (directData.mixedLocations.toList[4480]?).map SignedLocation.localIndex = some 16 := by
  decide +kernel

private theorem cover_number058 :
    directData.mixedMaps[40]!.pairNumbers[16]! = 4480 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c058 : checkMixedCover directData (66,58) = true := by
  apply mixed_cover_of_queries directData (66,58) 40 2 16 28 4480
  · exact cover_code058
  · apply location_index_of_list_query
    exact cover_location058
  · exact first066_mixed_map040
  · exact first066_mixed_dim2
  · exact cover_number058
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code059 : directData.orderedXor 66 59 = 168 := by
  decide +kernel

private theorem cover_location059 :
    (directData.mixedLocations.toList[4481]?).map SignedLocation.localIndex = some 16 := by
  decide +kernel

private theorem cover_number059 :
    directData.mixedMaps[168]!.pairNumbers[16]! = 4481 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c059 : checkMixedCover directData (66,59) = true := by
  apply mixed_cover_of_queries directData (66,59) 168 2 16 28 4481
  · exact cover_code059
  · apply location_index_of_list_query
    exact cover_location059
  · exact first066_mixed_map168
  · exact first066_mixed_dim2
  · exact cover_number059
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end PauliDirectGramDraft.FiniteBlockCertificates
