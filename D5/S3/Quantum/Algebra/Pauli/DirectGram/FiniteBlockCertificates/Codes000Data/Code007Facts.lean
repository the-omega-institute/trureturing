import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions

/-! Source-only exact finite query composition; successful kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes000Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates

theorem holo_representative_code007 :
    directData.holoMaps[7]!.representative = 3 := by
  exact projection_of_list_query directData.holoMaps 7 BlockMap.representative 3
    (by decide +kernel)

theorem holo_dimension_code007 :
    ((holoCoordinates directData).gram 7).dimension = 9 :=
  holo_dimension_of_queries directData 7 3 9
    holo_representative_code007 holo_gram_dimension003

theorem holo_shape_code007 :
    directData.holoMaps[7]!.representative < 5 ∧
      directData.holoMaps[7]!.signs.size = directData.holoMaps[7]!.pairNumbers.size ∧
      directData.holoMaps[7]!.pairNumbers.size =
        ((holoCoordinates directData).gram 7).dimension := by
  apply holo_shape_of_queries directData 7 3 9
    holo_representative_code007 (by decide)
  · exact projection_of_list_query directData.holoMaps 7
      (fun m : BlockMap => m.signs.size) 9 (by decide +kernel)
  · exact projection_of_list_query directData.holoMaps 7
      (fun m : BlockMap => m.pairNumbers.size) 9 (by decide +kernel)
  · exact holo_gram_dimension003

theorem mixed_representative_code007 :
    directData.mixedMaps[7]!.representative = 3 := by
  exact projection_of_list_query directData.mixedMaps 7 BlockMap.representative 3
    (by decide +kernel)

theorem mixed_dimension_code007 :
    ((mixedCoordinates directData).gram 7).dimension = 18 :=
  mixed_dimension_of_queries directData 7 3 18
    mixed_representative_code007 mixed_gram_dimension003

theorem mixed_shape_code007 :
    directData.mixedMaps[7]!.representative < 5 ∧
      directData.mixedMaps[7]!.signs.size = directData.mixedMaps[7]!.pairNumbers.size ∧
      directData.mixedMaps[7]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 7).dimension := by
  apply mixed_shape_of_queries directData 7 3 18
    mixed_representative_code007 (by decide)
  · exact projection_of_list_query directData.mixedMaps 7
      (fun m : BlockMap => m.signs.size) 18 (by decide +kernel)
  · exact projection_of_list_query directData.mixedMaps 7
      (fun m : BlockMap => m.pairNumbers.size) 18 (by decide +kernel)
  · exact mixed_gram_dimension003


end PauliDirectGramDraft.FiniteBlockCertificates.Codes000Data
