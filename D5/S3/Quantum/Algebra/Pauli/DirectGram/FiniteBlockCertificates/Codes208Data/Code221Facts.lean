/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/Code221Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code221 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/Code221Facts.holo_dimension_code221
   digest: Exact holo_dimension_code221 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers221 : Array Nat := #[183, 549, 662, 608, 719, 434, 884, 1895, 1970]
def holoSigns221 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code221 :
    (directData.holoMaps[221]!.representative,
      directData.holoMaps[221]!.pairNumbers,
      directData.holoMaps[221]!.signs) =
        (3,holoNumbers221,holoSigns221) := by
  exact projection_of_list_query directData.holoMaps 221
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers221,holoSigns221) (by decide +kernel)

theorem holo_representative_code221 : directData.holoMaps[221]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers221 holoSigns221 holo_map_data_code221

theorem holo_numbers_code221 : directData.holoMaps[221]!.pairNumbers = holoNumbers221 :=
  map_numbers_of_tuple _ 3 holoNumbers221 holoSigns221 holo_map_data_code221

theorem holo_signs_code221 : directData.holoMaps[221]!.signs = holoSigns221 :=
  map_signs_of_tuple _ 3 holoNumbers221 holoSigns221 holo_map_data_code221

theorem holo_dimension_code221 :
    ((holoCoordinates directData).gram 221).dimension = 9 :=
  holo_dimension_of_queries directData 221 3 9
    holo_representative_code221 holo_gram_dimension003

theorem holo_shape_code221 :
    directData.holoMaps[221]!.representative < 5 ∧
      directData.holoMaps[221]!.signs.size = directData.holoMaps[221]!.pairNumbers.size ∧
      directData.holoMaps[221]!.pairNumbers.size =
        ((holoCoordinates directData).gram 221).dimension := by
  apply holo_shape_of_queries directData 221 3 9
    holo_representative_code221 (by decide)
  · rw [holo_signs_code221]
    decide
  · rw [holo_numbers_code221]
    decide
  · exact holo_gram_dimension003

def mixedNumbers221 : Array Nat := #[186, 585, 717, 653, 785, 455, 989, 3159, 3291, 3227, 3359, 3486, 3431, 3557, 2675, 2873, 3995, 4193]
def mixedSigns221 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code221 :
    (directData.mixedMaps[221]!.representative,
      directData.mixedMaps[221]!.pairNumbers,
      directData.mixedMaps[221]!.signs) =
        (3,mixedNumbers221,mixedSigns221) := by
  exact projection_of_list_query directData.mixedMaps 221
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers221,mixedSigns221) (by decide +kernel)

theorem mixed_representative_code221 : directData.mixedMaps[221]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers221 mixedSigns221 mixed_map_data_code221

theorem mixed_numbers_code221 : directData.mixedMaps[221]!.pairNumbers = mixedNumbers221 :=
  map_numbers_of_tuple _ 3 mixedNumbers221 mixedSigns221 mixed_map_data_code221

theorem mixed_signs_code221 : directData.mixedMaps[221]!.signs = mixedSigns221 :=
  map_signs_of_tuple _ 3 mixedNumbers221 mixedSigns221 mixed_map_data_code221

theorem mixed_dimension_code221 :
    ((mixedCoordinates directData).gram 221).dimension = 18 :=
  mixed_dimension_of_queries directData 221 3 18
    mixed_representative_code221 mixed_gram_dimension003

theorem mixed_shape_code221 :
    directData.mixedMaps[221]!.representative < 5 ∧
      directData.mixedMaps[221]!.signs.size = directData.mixedMaps[221]!.pairNumbers.size ∧
      directData.mixedMaps[221]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 221).dimension := by
  apply mixed_shape_of_queries directData 221 3 18
    mixed_representative_code221 (by decide)
  · rw [mixed_signs_code221]
    decide
  · rw [mixed_numbers_code221]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data
