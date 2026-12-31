/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/FactsPart01
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/FactsPart01.holo_map_data_code059
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers059 : Array Nat := #[121, 1313, 1355, 1400, 1440, 1042, 1635, 1870, 2038]
def holoSigns059 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem holo_map_data_code059 :
    (directData.holoMaps[59]!.representative,
      directData.holoMaps[59]!.pairNumbers,
      directData.holoMaps[59]!.signs) =
        (3,holoNumbers059,holoSigns059) := by
  exact projection_of_list_query directData.holoMaps 59
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers059,holoSigns059) (by decide +kernel)

theorem holo_representative_code059 : directData.holoMaps[59]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers059 holoSigns059 holo_map_data_code059

theorem holo_numbers_code059 : directData.holoMaps[59]!.pairNumbers = holoNumbers059 :=
  map_numbers_of_tuple _ 3 holoNumbers059 holoSigns059 holo_map_data_code059

theorem holo_signs_code059 : directData.holoMaps[59]!.signs = holoSigns059 :=
  map_signs_of_tuple _ 3 holoNumbers059 holoSigns059 holo_map_data_code059

theorem holo_dimension_code059 :
    ((holoCoordinates directData).gram 59).dimension = 9 :=
  holo_dimension_of_queries directData 59 3 9
    holo_representative_code059 holo_gram_dimension003

theorem holo_shape_code059 :
    directData.holoMaps[59]!.representative < 5 ∧
      directData.holoMaps[59]!.signs.size = directData.holoMaps[59]!.pairNumbers.size ∧
      directData.holoMaps[59]!.pairNumbers.size =
        ((holoCoordinates directData).gram 59).dimension := by
  apply holo_shape_of_queries directData 59 3 9
    holo_representative_code059 (by decide)
  · rw [holo_signs_code059]
    decide
  · rw [holo_numbers_code059]
    decide
  · exact holo_gram_dimension003

def mixedNumbers059 : Array Nat := #[122, 1589, 1655, 1725, 1791, 1195, 2131, 3173, 3239, 3309, 3375, 3686, 3649, 3769, 2611, 3073, 3931, 4393]
def mixedSigns059 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code059 :
    (directData.mixedMaps[59]!.representative,
      directData.mixedMaps[59]!.pairNumbers,
      directData.mixedMaps[59]!.signs) =
        (3,mixedNumbers059,mixedSigns059) := by
  exact projection_of_list_query directData.mixedMaps 59
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers059,mixedSigns059) (by decide +kernel)

theorem mixed_representative_code059 : directData.mixedMaps[59]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers059 mixedSigns059 mixed_map_data_code059

theorem mixed_numbers_code059 : directData.mixedMaps[59]!.pairNumbers = mixedNumbers059 :=
  map_numbers_of_tuple _ 3 mixedNumbers059 mixedSigns059 mixed_map_data_code059

theorem mixed_signs_code059 : directData.mixedMaps[59]!.signs = mixedSigns059 :=
  map_signs_of_tuple _ 3 mixedNumbers059 mixedSigns059 mixed_map_data_code059

theorem mixed_dimension_code059 :
    ((mixedCoordinates directData).gram 59).dimension = 18 :=
  mixed_dimension_of_queries directData 59 3 18
    mixed_representative_code059 mixed_gram_dimension003

theorem mixed_shape_code059 :
    directData.mixedMaps[59]!.representative < 5 ∧
      directData.mixedMaps[59]!.signs.size = directData.mixedMaps[59]!.pairNumbers.size ∧
      directData.mixedMaps[59]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 59).dimension := by
  apply mixed_shape_of_queries directData 59 3 18
    mixed_representative_code059 (by decide)
  · rw [mixed_signs_code059]
    decide
  · rw [mixed_numbers_code059]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers060 : Array Nat := #[386, 1642, 1741]
def holoSigns060 : Array Int := #[1, 1, 1]

theorem holo_map_data_code060 :
    (directData.holoMaps[60]!.representative,
      directData.holoMaps[60]!.pairNumbers,
      directData.holoMaps[60]!.signs) =
        (4,holoNumbers060,holoSigns060) := by
  exact projection_of_list_query directData.holoMaps 60
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers060,holoSigns060) (by decide +kernel)

theorem holo_representative_code060 : directData.holoMaps[60]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers060 holoSigns060 holo_map_data_code060

theorem holo_numbers_code060 : directData.holoMaps[60]!.pairNumbers = holoNumbers060 :=
  map_numbers_of_tuple _ 4 holoNumbers060 holoSigns060 holo_map_data_code060

theorem holo_signs_code060 : directData.holoMaps[60]!.signs = holoSigns060 :=
  map_signs_of_tuple _ 4 holoNumbers060 holoSigns060 holo_map_data_code060

theorem holo_dimension_code060 :
    ((holoCoordinates directData).gram 60).dimension = 3 :=
  holo_dimension_of_queries directData 60 4 3
    holo_representative_code060 holo_gram_dimension004

theorem holo_shape_code060 :
    directData.holoMaps[60]!.representative < 5 ∧
      directData.holoMaps[60]!.signs.size = directData.holoMaps[60]!.pairNumbers.size ∧
      directData.holoMaps[60]!.pairNumbers.size =
        ((holoCoordinates directData).gram 60).dimension := by
  apply holo_shape_of_queries directData 60 4 3
    holo_representative_code060 (by decide)
  · rw [holo_signs_code060]
    decide
  · rw [holo_numbers_code060]
    decide
  · exact holo_gram_dimension004

def mixedNumbers060 : Array Nat := #[401, 2138, 2336, 3920, 4118, 4427]
def mixedSigns060 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code060 :
    (directData.mixedMaps[60]!.representative,
      directData.mixedMaps[60]!.pairNumbers,
      directData.mixedMaps[60]!.signs) =
        (4,mixedNumbers060,mixedSigns060) := by
  exact projection_of_list_query directData.mixedMaps 60
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers060,mixedSigns060) (by decide +kernel)

theorem mixed_representative_code060 : directData.mixedMaps[60]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers060 mixedSigns060 mixed_map_data_code060

theorem mixed_numbers_code060 : directData.mixedMaps[60]!.pairNumbers = mixedNumbers060 :=
  map_numbers_of_tuple _ 4 mixedNumbers060 mixedSigns060 mixed_map_data_code060

theorem mixed_signs_code060 : directData.mixedMaps[60]!.signs = mixedSigns060 :=
  map_signs_of_tuple _ 4 mixedNumbers060 mixedSigns060 mixed_map_data_code060

theorem mixed_dimension_code060 :
    ((mixedCoordinates directData).gram 60).dimension = 6 :=
  mixed_dimension_of_queries directData 60 4 6
    mixed_representative_code060 mixed_gram_dimension004

theorem mixed_shape_code060 :
    directData.mixedMaps[60]!.representative < 5 ∧
      directData.mixedMaps[60]!.signs.size = directData.mixedMaps[60]!.pairNumbers.size ∧
      directData.mixedMaps[60]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 60).dimension := by
  apply mixed_shape_of_queries directData 60 4 6
    mixed_representative_code060 (by decide)
  · rw [mixed_signs_code060]
    decide
  · rw [mixed_numbers_code060]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers061 : Array Nat := #[376, 1632, 1731]
def holoSigns061 : Array Int := #[1, 1, 1]

theorem holo_map_data_code061 :
    (directData.holoMaps[61]!.representative,
      directData.holoMaps[61]!.pairNumbers,
      directData.holoMaps[61]!.signs) =
        (4,holoNumbers061,holoSigns061) := by
  exact projection_of_list_query directData.holoMaps 61
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers061,holoSigns061) (by decide +kernel)

theorem holo_representative_code061 : directData.holoMaps[61]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers061 holoSigns061 holo_map_data_code061

theorem holo_numbers_code061 : directData.holoMaps[61]!.pairNumbers = holoNumbers061 :=
  map_numbers_of_tuple _ 4 holoNumbers061 holoSigns061 holo_map_data_code061

theorem holo_signs_code061 : directData.holoMaps[61]!.signs = holoSigns061 :=
  map_signs_of_tuple _ 4 holoNumbers061 holoSigns061 holo_map_data_code061

theorem holo_dimension_code061 :
    ((holoCoordinates directData).gram 61).dimension = 3 :=
  holo_dimension_of_queries directData 61 4 3
    holo_representative_code061 holo_gram_dimension004

theorem holo_shape_code061 :
    directData.holoMaps[61]!.representative < 5 ∧
      directData.holoMaps[61]!.signs.size = directData.holoMaps[61]!.pairNumbers.size ∧
      directData.holoMaps[61]!.pairNumbers.size =
        ((holoCoordinates directData).gram 61).dimension := by
  apply holo_shape_of_queries directData 61 4 3
    holo_representative_code061 (by decide)
  · rw [holo_signs_code061]
    decide
  · rw [holo_numbers_code061]
    decide
  · exact holo_gram_dimension004

def mixedNumbers061 : Array Nat := #[391, 2128, 2326, 3250, 3448, 3757]
def mixedSigns061 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code061 :
    (directData.mixedMaps[61]!.representative,
      directData.mixedMaps[61]!.pairNumbers,
      directData.mixedMaps[61]!.signs) =
        (4,mixedNumbers061,mixedSigns061) := by
  exact projection_of_list_query directData.mixedMaps 61
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers061,mixedSigns061) (by decide +kernel)

theorem mixed_representative_code061 : directData.mixedMaps[61]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers061 mixedSigns061 mixed_map_data_code061

theorem mixed_numbers_code061 : directData.mixedMaps[61]!.pairNumbers = mixedNumbers061 :=
  map_numbers_of_tuple _ 4 mixedNumbers061 mixedSigns061 mixed_map_data_code061

theorem mixed_signs_code061 : directData.mixedMaps[61]!.signs = mixedSigns061 :=
  map_signs_of_tuple _ 4 mixedNumbers061 mixedSigns061 mixed_map_data_code061

theorem mixed_dimension_code061 :
    ((mixedCoordinates directData).gram 61).dimension = 6 :=
  mixed_dimension_of_queries directData 61 4 6
    mixed_representative_code061 mixed_gram_dimension004

theorem mixed_shape_code061 :
    directData.mixedMaps[61]!.representative < 5 ∧
      directData.mixedMaps[61]!.signs.size = directData.mixedMaps[61]!.pairNumbers.size ∧
      directData.mixedMaps[61]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 61).dimension := by
  apply mixed_shape_of_queries directData 61 4 6
    mixed_representative_code061 (by decide)
  · rw [mixed_signs_code061]
    decide
  · rw [mixed_numbers_code061]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers062 : Array Nat := #[385, 1369, 1489]
def holoSigns062 : Array Int := #[1, 1, 1]

theorem holo_map_data_code062 :
    (directData.holoMaps[62]!.representative,
      directData.holoMaps[62]!.pairNumbers,
      directData.holoMaps[62]!.signs) =
        (4,holoNumbers062,holoSigns062) := by
  exact projection_of_list_query directData.holoMaps 62
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers062,holoSigns062) (by decide +kernel)

theorem holo_representative_code062 : directData.holoMaps[62]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers062 holoSigns062 holo_map_data_code062

theorem holo_numbers_code062 : directData.holoMaps[62]!.pairNumbers = holoNumbers062 :=
  map_numbers_of_tuple _ 4 holoNumbers062 holoSigns062 holo_map_data_code062

theorem holo_signs_code062 : directData.holoMaps[62]!.signs = holoSigns062 :=
  map_signs_of_tuple _ 4 holoNumbers062 holoSigns062 holo_map_data_code062

theorem holo_dimension_code062 :
    ((holoCoordinates directData).gram 62).dimension = 3 :=
  holo_dimension_of_queries directData 62 4 3
    holo_representative_code062 holo_gram_dimension004

theorem holo_shape_code062 :
    directData.holoMaps[62]!.representative < 5 ∧
      directData.holoMaps[62]!.signs.size = directData.holoMaps[62]!.pairNumbers.size ∧
      directData.holoMaps[62]!.pairNumbers.size =
        ((holoCoordinates directData).gram 62).dimension := by
  apply holo_shape_of_queries directData 62 4 3
    holo_representative_code062 (by decide)
  · rw [holo_signs_code062]
    decide
  · rw [holo_numbers_code062]
    decide
  · exact holo_gram_dimension004

def mixedNumbers062 : Array Nat := #[400, 1669, 1867, 3913, 4111, 4360]
def mixedSigns062 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code062 :
    (directData.mixedMaps[62]!.representative,
      directData.mixedMaps[62]!.pairNumbers,
      directData.mixedMaps[62]!.signs) =
        (4,mixedNumbers062,mixedSigns062) := by
  exact projection_of_list_query directData.mixedMaps 62
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers062,mixedSigns062) (by decide +kernel)

theorem mixed_representative_code062 : directData.mixedMaps[62]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers062 mixedSigns062 mixed_map_data_code062

theorem mixed_numbers_code062 : directData.mixedMaps[62]!.pairNumbers = mixedNumbers062 :=
  map_numbers_of_tuple _ 4 mixedNumbers062 mixedSigns062 mixed_map_data_code062

theorem mixed_signs_code062 : directData.mixedMaps[62]!.signs = mixedSigns062 :=
  map_signs_of_tuple _ 4 mixedNumbers062 mixedSigns062 mixed_map_data_code062

theorem mixed_dimension_code062 :
    ((mixedCoordinates directData).gram 62).dimension = 6 :=
  mixed_dimension_of_queries directData 62 4 6
    mixed_representative_code062 mixed_gram_dimension004

theorem mixed_shape_code062 :
    directData.mixedMaps[62]!.representative < 5 ∧
      directData.mixedMaps[62]!.signs.size = directData.mixedMaps[62]!.pairNumbers.size ∧
      directData.mixedMaps[62]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 62).dimension := by
  apply mixed_shape_of_queries directData 62 4 6
    mixed_representative_code062 (by decide)
  · rw [mixed_signs_code062]
    decide
  · rw [mixed_numbers_code062]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers063 : Array Nat := #[375, 1359, 1479]
def holoSigns063 : Array Int := #[1, 1, 1]

theorem holo_map_data_code063 :
    (directData.holoMaps[63]!.representative,
      directData.holoMaps[63]!.pairNumbers,
      directData.holoMaps[63]!.signs) =
        (4,holoNumbers063,holoSigns063) := by
  exact projection_of_list_query directData.holoMaps 63
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers063,holoSigns063) (by decide +kernel)

theorem holo_representative_code063 : directData.holoMaps[63]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers063 holoSigns063 holo_map_data_code063

theorem holo_numbers_code063 : directData.holoMaps[63]!.pairNumbers = holoNumbers063 :=
  map_numbers_of_tuple _ 4 holoNumbers063 holoSigns063 holo_map_data_code063

theorem holo_signs_code063 : directData.holoMaps[63]!.signs = holoSigns063 :=
  map_signs_of_tuple _ 4 holoNumbers063 holoSigns063 holo_map_data_code063

theorem holo_dimension_code063 :
    ((holoCoordinates directData).gram 63).dimension = 3 :=
  holo_dimension_of_queries directData 63 4 3
    holo_representative_code063 holo_gram_dimension004

theorem holo_shape_code063 :
    directData.holoMaps[63]!.representative < 5 ∧
      directData.holoMaps[63]!.signs.size = directData.holoMaps[63]!.pairNumbers.size ∧
      directData.holoMaps[63]!.pairNumbers.size =
        ((holoCoordinates directData).gram 63).dimension := by
  apply holo_shape_of_queries directData 63 4 3
    holo_representative_code063 (by decide)
  · rw [holo_signs_code063]
    decide
  · rw [holo_numbers_code063]
    decide
  · exact holo_gram_dimension004

def mixedNumbers063 : Array Nat := #[390, 1659, 1857, 3243, 3441, 3690]
def mixedSigns063 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code063 :
    (directData.mixedMaps[63]!.representative,
      directData.mixedMaps[63]!.pairNumbers,
      directData.mixedMaps[63]!.signs) =
        (4,mixedNumbers063,mixedSigns063) := by
  exact projection_of_list_query directData.mixedMaps 63
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers063,mixedSigns063) (by decide +kernel)

theorem mixed_representative_code063 : directData.mixedMaps[63]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers063 mixedSigns063 mixed_map_data_code063

theorem mixed_numbers_code063 : directData.mixedMaps[63]!.pairNumbers = mixedNumbers063 :=
  map_numbers_of_tuple _ 4 mixedNumbers063 mixedSigns063 mixed_map_data_code063

theorem mixed_signs_code063 : directData.mixedMaps[63]!.signs = mixedSigns063 :=
  map_signs_of_tuple _ 4 mixedNumbers063 mixedSigns063 mixed_map_data_code063

theorem mixed_dimension_code063 :
    ((mixedCoordinates directData).gram 63).dimension = 6 :=
  mixed_dimension_of_queries directData 63 4 6
    mixed_representative_code063 mixed_gram_dimension004

theorem mixed_shape_code063 :
    directData.mixedMaps[63]!.representative < 5 ∧
      directData.mixedMaps[63]!.signs.size = directData.mixedMaps[63]!.pairNumbers.size ∧
      directData.mixedMaps[63]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 63).dimension := by
  apply mixed_shape_of_queries directData 63 4 6
    mixed_representative_code063 (by decide)
  · rw [mixed_signs_code063]
    decide
  · rw [mixed_numbers_code063]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data
