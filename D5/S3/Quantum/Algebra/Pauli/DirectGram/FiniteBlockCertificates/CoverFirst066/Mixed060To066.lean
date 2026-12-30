import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CoverQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared

/-! Exact inverse-map coverage for the final first-coordinate branch. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates

open Quartic Quartic.Generated DirectBlockAssembly
open Quartic.Generated.FiniteRowCertificates
open Quartic.Generated.FiniteRowCertificates.First066Data

private theorem cover_code060 : directData.orderedXor 66 60 = 160 := by
  decide +kernel

private theorem cover_location060 :
    (directData.mixedLocations.toList[4482]?).map SignedLocation.localIndex = some 16 := by
  decide +kernel

private theorem cover_number060 :
    directData.mixedMaps[160]!.pairNumbers[16]! = 4482 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c060 : checkMixedCover directData (66,60) = true := by
  apply mixed_cover_of_queries directData (66,60) 160 2 16 28 4482
  · exact cover_code060
  · apply location_index_of_list_query
    exact cover_location060
  · exact first066_mixed_map160
  · exact first066_mixed_dim2
  · exact cover_number060
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code061 : directData.orderedXor 66 61 = 36 := by
  decide +kernel

private theorem cover_location061 :
    (directData.mixedLocations.toList[4483]?).map SignedLocation.localIndex = some 16 := by
  decide +kernel

private theorem cover_number061 :
    directData.mixedMaps[36]!.pairNumbers[16]! = 4483 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c061 : checkMixedCover directData (66,61) = true := by
  apply mixed_cover_of_queries directData (66,61) 36 2 16 28 4483
  · exact cover_code061
  · apply location_index_of_list_query
    exact cover_location061
  · exact first066_mixed_map036
  · exact first066_mixed_dim2
  · exact cover_number061
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code062 : directData.orderedXor 66 62 = 100 := by
  decide +kernel

private theorem cover_location062 :
    (directData.mixedLocations.toList[4484]?).map SignedLocation.localIndex = some 16 := by
  decide +kernel

private theorem cover_number062 :
    directData.mixedMaps[100]!.pairNumbers[16]! = 4484 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c062 : checkMixedCover directData (66,62) = true := by
  apply mixed_cover_of_queries directData (66,62) 100 2 16 28 4484
  · exact cover_code062
  · apply location_index_of_list_query
    exact cover_location062
  · exact first066_mixed_map100
  · exact first066_mixed_dim2
  · exact cover_number062
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code063 : directData.orderedXor 66 63 = 96 := by
  decide +kernel

private theorem cover_location063 :
    (directData.mixedLocations.toList[4485]?).map SignedLocation.localIndex = some 16 := by
  decide +kernel

private theorem cover_number063 :
    directData.mixedMaps[96]!.pairNumbers[16]! = 4485 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c063 : checkMixedCover directData (66,63) = true := by
  apply mixed_cover_of_queries directData (66,63) 96 2 16 28 4485
  · exact cover_code063
  · apply location_index_of_list_query
    exact cover_location063
  · exact first066_mixed_map096
  · exact first066_mixed_dim2
  · exact cover_number063
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code064 : directData.orderedXor 66 64 = 34 := by
  decide +kernel

private theorem cover_location064 :
    (directData.mixedLocations.toList[4486]?).map SignedLocation.localIndex = some 39 := by
  decide +kernel

private theorem cover_number064 :
    directData.mixedMaps[34]!.pairNumbers[39]! = 4486 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c064 : checkMixedCover directData (66,64) = true := by
  apply mixed_cover_of_queries directData (66,64) 34 1 39 40 4486
  · exact cover_code064
  · apply location_index_of_list_query
    exact cover_location064
  · exact first066_mixed_map034
  · exact first066_mixed_dim1
  · exact cover_number064
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code065 : directData.orderedXor 66 65 = 2 := by
  decide +kernel

private theorem cover_location065 :
    (directData.mixedLocations.toList[4487]?).map SignedLocation.localIndex = some 39 := by
  decide +kernel

private theorem cover_number065 :
    directData.mixedMaps[2]!.pairNumbers[39]! = 4487 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c065 : checkMixedCover directData (66,65) = true := by
  apply mixed_cover_of_queries directData (66,65) 2 1 39 40 4487
  · exact cover_code065
  · apply location_index_of_list_query
    exact cover_location065
  · exact first066_mixed_map002
  · exact first066_mixed_dim1
  · exact cover_number065
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code066 : directData.orderedXor 66 66 = 0 := by
  decide +kernel

private theorem cover_location066 :
    (directData.mixedLocations.toList[4488]?).map SignedLocation.localIndex = some 66 := by
  decide +kernel

private theorem cover_number066 :
    directData.mixedMaps[0]!.pairNumbers[66]! = 4488 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c066 : checkMixedCover directData (66,66) = true := by
  apply mixed_cover_of_queries directData (66,66) 0 0 66 67 4488
  · exact cover_code066
  · apply location_index_of_list_query
    exact cover_location066
  · exact first066_mixed_map000
  · exact first066_mixed_dim0
  · exact cover_number066
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end PauliDirectGramDraft.FiniteBlockCertificates
