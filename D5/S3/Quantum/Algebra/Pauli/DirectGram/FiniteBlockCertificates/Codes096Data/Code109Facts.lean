/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/Code109Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code109 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/Code109Facts.holo_dimension_code109
   digest: Exact holo_dimension_code109 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers109 : Array Nat := #[604, 1623, 1753]
def holoSigns109 : Array Int := #[1, 1, 1]

theorem holo_map_data_code109 :
    (directData.holoMaps[109]!.representative,
      directData.holoMaps[109]!.pairNumbers,
      directData.holoMaps[109]!.signs) =
        (4,holoNumbers109,holoSigns109) := by
  exact projection_of_list_query directData.holoMaps 109
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers109,holoSigns109) (by decide +kernel)

theorem holo_representative_code109 : directData.holoMaps[109]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers109 holoSigns109 holo_map_data_code109

theorem holo_numbers_code109 : directData.holoMaps[109]!.pairNumbers = holoNumbers109 :=
  map_numbers_of_tuple _ 4 holoNumbers109 holoSigns109 holo_map_data_code109

theorem holo_signs_code109 : directData.holoMaps[109]!.signs = holoSigns109 :=
  map_signs_of_tuple _ 4 holoNumbers109 holoSigns109 holo_map_data_code109

theorem holo_dimension_code109 :
    ((holoCoordinates directData).gram 109).dimension = 3 :=
  holo_dimension_of_queries directData 109 4 3
    holo_representative_code109 holo_gram_dimension004

theorem holo_shape_code109 :
    directData.holoMaps[109]!.representative < 5 ∧
      directData.holoMaps[109]!.signs.size = directData.holoMaps[109]!.pairNumbers.size ∧
      directData.holoMaps[109]!.pairNumbers.size =
        ((holoCoordinates directData).gram 109).dimension := by
  apply holo_shape_of_queries directData 109 4 3
    holo_representative_code109 (by decide)
  · rw [holo_signs_code109]
    decide
  · rw [holo_numbers_code109]
    decide
  · exact holo_gram_dimension004

def mixedNumbers109 : Array Nat := #[649, 2119, 2383, 2581, 2845, 3091]
def mixedSigns109 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code109 :
    (directData.mixedMaps[109]!.representative,
      directData.mixedMaps[109]!.pairNumbers,
      directData.mixedMaps[109]!.signs) =
        (4,mixedNumbers109,mixedSigns109) := by
  exact projection_of_list_query directData.mixedMaps 109
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers109,mixedSigns109) (by decide +kernel)

theorem mixed_representative_code109 : directData.mixedMaps[109]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers109 mixedSigns109 mixed_map_data_code109

theorem mixed_numbers_code109 : directData.mixedMaps[109]!.pairNumbers = mixedNumbers109 :=
  map_numbers_of_tuple _ 4 mixedNumbers109 mixedSigns109 mixed_map_data_code109

theorem mixed_signs_code109 : directData.mixedMaps[109]!.signs = mixedSigns109 :=
  map_signs_of_tuple _ 4 mixedNumbers109 mixedSigns109 mixed_map_data_code109

theorem mixed_dimension_code109 :
    ((mixedCoordinates directData).gram 109).dimension = 6 :=
  mixed_dimension_of_queries directData 109 4 6
    mixed_representative_code109 mixed_gram_dimension004

theorem mixed_shape_code109 :
    directData.mixedMaps[109]!.representative < 5 ∧
      directData.mixedMaps[109]!.signs.size = directData.mixedMaps[109]!.pairNumbers.size ∧
      directData.mixedMaps[109]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 109).dimension := by
  apply mixed_shape_of_queries directData 109 4 6
    mixed_representative_code109 (by decide)
  · rw [mixed_signs_code109]
    decide
  · rw [mixed_numbers_code109]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data
