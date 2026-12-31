/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/Code229Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code229 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/Code229Facts.holo_dimension_code229
   digest: Exact holo_dimension_code229 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers229 : Array Nat := #[717, 1692, 1755]
def holoSigns229 : Array Int := #[1, 1, 1]

theorem holo_map_data_code229 :
    (directData.holoMaps[229]!.representative,
      directData.holoMaps[229]!.pairNumbers,
      directData.holoMaps[229]!.signs) =
        (4,holoNumbers229,holoSigns229) := by
  exact projection_of_list_query directData.holoMaps 229
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers229,holoSigns229) (by decide +kernel)

theorem holo_representative_code229 : directData.holoMaps[229]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers229 holoSigns229 holo_map_data_code229

theorem holo_numbers_code229 : directData.holoMaps[229]!.pairNumbers = holoNumbers229 :=
  map_numbers_of_tuple _ 4 holoNumbers229 holoSigns229 holo_map_data_code229

theorem holo_signs_code229 : directData.holoMaps[229]!.signs = holoSigns229 :=
  map_signs_of_tuple _ 4 holoNumbers229 holoSigns229 holo_map_data_code229

theorem holo_dimension_code229 :
    ((holoCoordinates directData).gram 229).dimension = 3 :=
  holo_dimension_of_queries directData 229 4 3
    holo_representative_code229 holo_gram_dimension004

theorem holo_shape_code229 :
    directData.holoMaps[229]!.representative < 5 ∧
      directData.holoMaps[229]!.signs.size = directData.holoMaps[229]!.pairNumbers.size ∧
      directData.holoMaps[229]!.pairNumbers.size =
        ((holoCoordinates directData).gram 229).dimension := by
  apply holo_shape_of_queries directData 229 4 3
    holo_representative_code229 (by decide)
  · rw [holo_signs_code229]
    decide
  · rw [holo_numbers_code229]
    decide
  · exact holo_gram_dimension004

def mixedNumbers229 : Array Nat := #[783, 2253, 2385, 2715, 2847, 3093]
def mixedSigns229 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code229 :
    (directData.mixedMaps[229]!.representative,
      directData.mixedMaps[229]!.pairNumbers,
      directData.mixedMaps[229]!.signs) =
        (4,mixedNumbers229,mixedSigns229) := by
  exact projection_of_list_query directData.mixedMaps 229
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers229,mixedSigns229) (by decide +kernel)

theorem mixed_representative_code229 : directData.mixedMaps[229]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers229 mixedSigns229 mixed_map_data_code229

theorem mixed_numbers_code229 : directData.mixedMaps[229]!.pairNumbers = mixedNumbers229 :=
  map_numbers_of_tuple _ 4 mixedNumbers229 mixedSigns229 mixed_map_data_code229

theorem mixed_signs_code229 : directData.mixedMaps[229]!.signs = mixedSigns229 :=
  map_signs_of_tuple _ 4 mixedNumbers229 mixedSigns229 mixed_map_data_code229

theorem mixed_dimension_code229 :
    ((mixedCoordinates directData).gram 229).dimension = 6 :=
  mixed_dimension_of_queries directData 229 4 6
    mixed_representative_code229 mixed_gram_dimension004

theorem mixed_shape_code229 :
    directData.mixedMaps[229]!.representative < 5 ∧
      directData.mixedMaps[229]!.signs.size = directData.mixedMaps[229]!.pairNumbers.size ∧
      directData.mixedMaps[229]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 229).dimension := by
  apply mixed_shape_of_queries directData 229 4 6
    mixed_representative_code229 (by decide)
  · rw [mixed_signs_code229]
    decide
  · rw [mixed_numbers_code229]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data
