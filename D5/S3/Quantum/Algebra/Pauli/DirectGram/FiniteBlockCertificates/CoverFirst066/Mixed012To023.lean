import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CoverQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared

/-! Exact inverse-map coverage for the final first-coordinate branch. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates

open Quartic Quartic.Generated DirectBlockAssembly
open Quartic.Generated.FiniteRowCertificates
open Quartic.Generated.FiniteRowCertificates.First066Data

private theorem cover_code012 : directData.orderedXor 66 12 = 112 := by
  decide +kernel

private theorem cover_location012 :
    (directData.mixedLocations.toList[4434]?).map SignedLocation.localIndex = some 11 := by
  decide +kernel

private theorem cover_number012 :
    directData.mixedMaps[112]!.pairNumbers[11]! = 4434 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c012 : checkMixedCover directData (66,12) = true := by
  apply mixed_cover_of_queries directData (66,12) 112 3 11 18 4434
  · exact cover_code012
  · apply location_index_of_list_query
    exact cover_location012
  · exact first066_mixed_map112
  · exact first066_mixed_dim3
  · exact cover_number012
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code013 : directData.orderedXor 66 13 = 120 := by
  decide +kernel

private theorem cover_location013 :
    (directData.mixedLocations.toList[4435]?).map SignedLocation.localIndex = some 5 := by
  decide +kernel

private theorem cover_number013 :
    directData.mixedMaps[120]!.pairNumbers[5]! = 4435 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c013 : checkMixedCover directData (66,13) = true := by
  apply mixed_cover_of_queries directData (66,13) 120 4 5 6 4435
  · exact cover_code013
  · apply location_index_of_list_query
    exact cover_location013
  · exact first066_mixed_map120
  · exact first066_mixed_dim4
  · exact cover_number013
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code014 : directData.orderedXor 66 14 = 248 := by
  decide +kernel

private theorem cover_location014 :
    (directData.mixedLocations.toList[4436]?).map SignedLocation.localIndex = some 5 := by
  decide +kernel

private theorem cover_number014 :
    directData.mixedMaps[248]!.pairNumbers[5]! = 4436 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c014 : checkMixedCover directData (66,14) = true := by
  apply mixed_cover_of_queries directData (66,14) 248 4 5 6 4436
  · exact cover_code014
  · apply location_index_of_list_query
    exact cover_location014
  · exact first066_mixed_map248
  · exact first066_mixed_dim4
  · exact cover_number014
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code015 : directData.orderedXor 66 15 = 240 := by
  decide +kernel

private theorem cover_location015 :
    (directData.mixedLocations.toList[4437]?).map SignedLocation.localIndex = some 5 := by
  decide +kernel

private theorem cover_number015 :
    directData.mixedMaps[240]!.pairNumbers[5]! = 4437 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c015 : checkMixedCover directData (66,15) = true := by
  apply mixed_cover_of_queries directData (66,15) 240 4 5 6 4437
  · exact cover_code015
  · apply location_index_of_list_query
    exact cover_location015
  · exact first066_mixed_map240
  · exact first066_mixed_dim4
  · exact cover_number015
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code016 : directData.orderedXor 66 16 = 50 := by
  decide +kernel

private theorem cover_location016 :
    (directData.mixedLocations.toList[4438]?).map SignedLocation.localIndex = some 19 := by
  decide +kernel

private theorem cover_number016 :
    directData.mixedMaps[50]!.pairNumbers[19]! = 4438 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c016 : checkMixedCover directData (66,16) = true := by
  apply mixed_cover_of_queries directData (66,16) 50 2 19 28 4438
  · exact cover_code016
  · apply location_index_of_list_query
    exact cover_location016
  · exact first066_mixed_map050
  · exact first066_mixed_dim2
  · exact cover_number016
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code017 : directData.orderedXor 66 17 = 58 := by
  decide +kernel

private theorem cover_location017 :
    (directData.mixedLocations.toList[4439]?).map SignedLocation.localIndex = some 13 := by
  decide +kernel

private theorem cover_number017 :
    directData.mixedMaps[58]!.pairNumbers[13]! = 4439 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c017 : checkMixedCover directData (66,17) = true := by
  apply mixed_cover_of_queries directData (66,17) 58 3 13 18 4439
  · exact cover_code017
  · apply location_index_of_list_query
    exact cover_location017
  · exact first066_mixed_map058
  · exact first066_mixed_dim3
  · exact cover_number017
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code018 : directData.orderedXor 66 18 = 186 := by
  decide +kernel

private theorem cover_location018 :
    (directData.mixedLocations.toList[4440]?).map SignedLocation.localIndex = some 13 := by
  decide +kernel

private theorem cover_number018 :
    directData.mixedMaps[186]!.pairNumbers[13]! = 4440 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c018 : checkMixedCover directData (66,18) = true := by
  apply mixed_cover_of_queries directData (66,18) 186 3 13 18 4440
  · exact cover_code018
  · apply location_index_of_list_query
    exact cover_location018
  · exact first066_mixed_map186
  · exact first066_mixed_dim3
  · exact cover_number018
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code019 : directData.orderedXor 66 19 = 178 := by
  decide +kernel

private theorem cover_location019 :
    (directData.mixedLocations.toList[4441]?).map SignedLocation.localIndex = some 13 := by
  decide +kernel

private theorem cover_number019 :
    directData.mixedMaps[178]!.pairNumbers[13]! = 4441 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c019 : checkMixedCover directData (66,19) = true := by
  apply mixed_cover_of_queries directData (66,19) 178 3 13 18 4441
  · exact cover_code019
  · apply location_index_of_list_query
    exact cover_location019
  · exact first066_mixed_map178
  · exact first066_mixed_dim3
  · exact cover_number019
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code020 : directData.orderedXor 66 20 = 54 := by
  decide +kernel

private theorem cover_location020 :
    (directData.mixedLocations.toList[4442]?).map SignedLocation.localIndex = some 13 := by
  decide +kernel

private theorem cover_number020 :
    directData.mixedMaps[54]!.pairNumbers[13]! = 4442 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c020 : checkMixedCover directData (66,20) = true := by
  apply mixed_cover_of_queries directData (66,20) 54 3 13 18 4442
  · exact cover_code020
  · apply location_index_of_list_query
    exact cover_location020
  · exact first066_mixed_map054
  · exact first066_mixed_dim3
  · exact cover_number020
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code021 : directData.orderedXor 66 21 = 118 := by
  decide +kernel

private theorem cover_location021 :
    (directData.mixedLocations.toList[4443]?).map SignedLocation.localIndex = some 13 := by
  decide +kernel

private theorem cover_number021 :
    directData.mixedMaps[118]!.pairNumbers[13]! = 4443 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c021 : checkMixedCover directData (66,21) = true := by
  apply mixed_cover_of_queries directData (66,21) 118 3 13 18 4443
  · exact cover_code021
  · apply location_index_of_list_query
    exact cover_location021
  · exact first066_mixed_map118
  · exact first066_mixed_dim3
  · exact cover_number021
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code022 : directData.orderedXor 66 22 = 114 := by
  decide +kernel

private theorem cover_location022 :
    (directData.mixedLocations.toList[4444]?).map SignedLocation.localIndex = some 13 := by
  decide +kernel

private theorem cover_number022 :
    directData.mixedMaps[114]!.pairNumbers[13]! = 4444 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c022 : checkMixedCover directData (66,22) = true := by
  apply mixed_cover_of_queries directData (66,22) 114 3 13 18 4444
  · exact cover_code022
  · apply location_index_of_list_query
    exact cover_location022
  · exact first066_mixed_map114
  · exact first066_mixed_dim3
  · exact cover_number022
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cover_code023 : directData.orderedXor 66 23 = 18 := by
  decide +kernel

private theorem cover_location023 :
    (directData.mixedLocations.toList[4445]?).map SignedLocation.localIndex = some 19 := by
  decide +kernel

private theorem cover_number023 :
    directData.mixedMaps[18]!.pairNumbers[19]! = 4445 := by
  apply row_array_entry_of_list_query
  decide +kernel

theorem mixed_cover_a066_c023 : checkMixedCover directData (66,23) = true := by
  apply mixed_cover_of_queries directData (66,23) 18 2 19 28 4445
  · exact cover_code023
  · apply location_index_of_list_query
    exact cover_location023
  · exact first066_mixed_map018
  · exact first066_mixed_dim2
  · exact cover_number023
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end PauliDirectGramDraft.FiniteBlockCertificates
