import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CoverQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared

/-! Exact inverse-map coverage for the final first-coordinate branch. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates

open Quartic Quartic.Generated DirectBlockAssembly
open Quartic.Generated.FiniteRowCertificates
open Quartic.Generated.FiniteRowCertificates.First066Data

private theorem cover_code000 : directData.orderedXor 66 0 = 48 := by
  decide +kernel

private theorem cover_location000 :
    (directData.mixedLocations.toList[4422]?).map SignedLocation.localIndex = some 17 := by
  decide +kernel

private theorem cover_number000 :
    directData.mixedMaps[48]!.pairNumbers[17]! = 4422 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c000 : checkMixedCover directData (66,0) = true := by
  apply mixed_cover_of_queries directData (66,0) 48 2 17 28 4422
  · exact cover_code000
  · apply location_index_of_list_query
    exact cover_location000
  · exact first066_mixed_map048
  · exact first066_mixed_dim2
  · exact cover_number000
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code001 : directData.orderedXor 66 1 = 56 := by
  decide +kernel

private theorem cover_location001 :
    (directData.mixedLocations.toList[4423]?).map SignedLocation.localIndex = some 11 := by
  decide +kernel

private theorem cover_number001 :
    directData.mixedMaps[56]!.pairNumbers[11]! = 4423 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c001 : checkMixedCover directData (66,1) = true := by
  apply mixed_cover_of_queries directData (66,1) 56 3 11 18 4423
  · exact cover_code001
  · apply location_index_of_list_query
    exact cover_location001
  · exact first066_mixed_map056
  · exact first066_mixed_dim3
  · exact cover_number001
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code002 : directData.orderedXor 66 2 = 184 := by
  decide +kernel

private theorem cover_location002 :
    (directData.mixedLocations.toList[4424]?).map SignedLocation.localIndex = some 11 := by
  decide +kernel

private theorem cover_number002 :
    directData.mixedMaps[184]!.pairNumbers[11]! = 4424 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c002 : checkMixedCover directData (66,2) = true := by
  apply mixed_cover_of_queries directData (66,2) 184 3 11 18 4424
  · exact cover_code002
  · apply location_index_of_list_query
    exact cover_location002
  · exact first066_mixed_map184
  · exact first066_mixed_dim3
  · exact cover_number002
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code003 : directData.orderedXor 66 3 = 176 := by
  decide +kernel

private theorem cover_location003 :
    (directData.mixedLocations.toList[4425]?).map SignedLocation.localIndex = some 11 := by
  decide +kernel

private theorem cover_number003 :
    directData.mixedMaps[176]!.pairNumbers[11]! = 4425 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c003 : checkMixedCover directData (66,3) = true := by
  apply mixed_cover_of_queries directData (66,3) 176 3 11 18 4425
  · exact cover_code003
  · apply location_index_of_list_query
    exact cover_location003
  · exact first066_mixed_map176
  · exact first066_mixed_dim3
  · exact cover_number003
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code004 : directData.orderedXor 66 4 = 52 := by
  decide +kernel

private theorem cover_location004 :
    (directData.mixedLocations.toList[4426]?).map SignedLocation.localIndex = some 11 := by
  decide +kernel

private theorem cover_number004 :
    directData.mixedMaps[52]!.pairNumbers[11]! = 4426 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c004 : checkMixedCover directData (66,4) = true := by
  apply mixed_cover_of_queries directData (66,4) 52 3 11 18 4426
  · exact cover_code004
  · apply location_index_of_list_query
    exact cover_location004
  · exact first066_mixed_map052
  · exact first066_mixed_dim3
  · exact cover_number004
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code005 : directData.orderedXor 66 5 = 60 := by
  decide +kernel

private theorem cover_location005 :
    (directData.mixedLocations.toList[4427]?).map SignedLocation.localIndex = some 5 := by
  decide +kernel

private theorem cover_number005 :
    directData.mixedMaps[60]!.pairNumbers[5]! = 4427 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c005 : checkMixedCover directData (66,5) = true := by
  apply mixed_cover_of_queries directData (66,5) 60 4 5 6 4427
  · exact cover_code005
  · apply location_index_of_list_query
    exact cover_location005
  · exact first066_mixed_map060
  · exact first066_mixed_dim4
  · exact cover_number005
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code006 : directData.orderedXor 66 6 = 188 := by
  decide +kernel

private theorem cover_location006 :
    (directData.mixedLocations.toList[4428]?).map SignedLocation.localIndex = some 5 := by
  decide +kernel

private theorem cover_number006 :
    directData.mixedMaps[188]!.pairNumbers[5]! = 4428 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c006 : checkMixedCover directData (66,6) = true := by
  apply mixed_cover_of_queries directData (66,6) 188 4 5 6 4428
  · exact cover_code006
  · apply location_index_of_list_query
    exact cover_location006
  · exact first066_mixed_map188
  · exact first066_mixed_dim4
  · exact cover_number006
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code007 : directData.orderedXor 66 7 = 180 := by
  decide +kernel

private theorem cover_location007 :
    (directData.mixedLocations.toList[4429]?).map SignedLocation.localIndex = some 5 := by
  decide +kernel

private theorem cover_number007 :
    directData.mixedMaps[180]!.pairNumbers[5]! = 4429 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c007 : checkMixedCover directData (66,7) = true := by
  apply mixed_cover_of_queries directData (66,7) 180 4 5 6 4429
  · exact cover_code007
  · apply location_index_of_list_query
    exact cover_location007
  · exact first066_mixed_map180
  · exact first066_mixed_dim4
  · exact cover_number007
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code008 : directData.orderedXor 66 8 = 116 := by
  decide +kernel

private theorem cover_location008 :
    (directData.mixedLocations.toList[4430]?).map SignedLocation.localIndex = some 11 := by
  decide +kernel

private theorem cover_number008 :
    directData.mixedMaps[116]!.pairNumbers[11]! = 4430 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c008 : checkMixedCover directData (66,8) = true := by
  apply mixed_cover_of_queries directData (66,8) 116 3 11 18 4430
  · exact cover_code008
  · apply location_index_of_list_query
    exact cover_location008
  · exact first066_mixed_map116
  · exact first066_mixed_dim3
  · exact cover_number008
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code009 : directData.orderedXor 66 9 = 124 := by
  decide +kernel

private theorem cover_location009 :
    (directData.mixedLocations.toList[4431]?).map SignedLocation.localIndex = some 5 := by
  decide +kernel

private theorem cover_number009 :
    directData.mixedMaps[124]!.pairNumbers[5]! = 4431 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c009 : checkMixedCover directData (66,9) = true := by
  apply mixed_cover_of_queries directData (66,9) 124 4 5 6 4431
  · exact cover_code009
  · apply location_index_of_list_query
    exact cover_location009
  · exact first066_mixed_map124
  · exact first066_mixed_dim4
  · exact cover_number009
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code010 : directData.orderedXor 66 10 = 252 := by
  decide +kernel

private theorem cover_location010 :
    (directData.mixedLocations.toList[4432]?).map SignedLocation.localIndex = some 5 := by
  decide +kernel

private theorem cover_number010 :
    directData.mixedMaps[252]!.pairNumbers[5]! = 4432 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c010 : checkMixedCover directData (66,10) = true := by
  apply mixed_cover_of_queries directData (66,10) 252 4 5 6 4432
  · exact cover_code010
  · apply location_index_of_list_query
    exact cover_location010
  · exact first066_mixed_map252
  · exact first066_mixed_dim4
  · exact cover_number010
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code011 : directData.orderedXor 66 11 = 244 := by
  decide +kernel

private theorem cover_location011 :
    (directData.mixedLocations.toList[4433]?).map SignedLocation.localIndex = some 5 := by
  decide +kernel

private theorem cover_number011 :
    directData.mixedMaps[244]!.pairNumbers[5]! = 4433 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c011 : checkMixedCover directData (66,11) = true := by
  apply mixed_cover_of_queries directData (66,11) 244 4 5 6 4433
  · exact cover_code011
  · apply location_index_of_list_query
    exact cover_location011
  · exact first066_mixed_map244
  · exact first066_mixed_dim4
  · exact cover_number011
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end PauliDirectGramDraft.FiniteBlockCertificates
