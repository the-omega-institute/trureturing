/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/FactsPart01
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/FactsPart01.holo_map_data_code187
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers187 : Array Nat := #[186, 1314, 1397, 1358, 1439, 1091, 1670, 1898, 2039]
def holoSigns187 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code187 :
    (directData.holoMaps[187]!.representative,
      directData.holoMaps[187]!.pairNumbers,
      directData.holoMaps[187]!.signs) =
        (3,holoNumbers187,holoSigns187) := by
  exact projection_of_list_query directData.holoMaps 187
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers187,holoSigns187) (by decide +kernel)

theorem holo_representative_code187 : directData.holoMaps[187]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers187 holoSigns187 holo_map_data_code187

theorem holo_numbers_code187 : directData.holoMaps[187]!.pairNumbers = holoNumbers187 :=
  map_numbers_of_tuple _ 3 holoNumbers187 holoSigns187 holo_map_data_code187

theorem holo_signs_code187 : directData.holoMaps[187]!.signs = holoSigns187 :=
  map_signs_of_tuple _ 3 holoNumbers187 holoSigns187 holo_map_data_code187

theorem holo_dimension_code187 :
    ((holoCoordinates directData).gram 187).dimension = 9 :=
  holo_dimension_of_queries directData 187 3 9
    holo_representative_code187 holo_gram_dimension003

theorem holo_shape_code187 :
    directData.holoMaps[187]!.representative < 5 ∧
      directData.holoMaps[187]!.signs.size = directData.holoMaps[187]!.pairNumbers.size ∧
      directData.holoMaps[187]!.pairNumbers.size =
        ((holoCoordinates directData).gram 187).dimension := by
  apply holo_shape_of_queries directData 187 3 9
    holo_representative_code187 (by decide)
  · rw [holo_signs_code187]
    decide
  · rw [holo_numbers_code187]
    decide
  · exact holo_gram_dimension003

def mixedNumbers187 : Array Nat := #[189, 1590, 1722, 1658, 1790, 1262, 2198, 3174, 3306, 3242, 3374, 3687, 3650, 3770, 2678, 3074, 3998, 4394]
def mixedSigns187 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code187 :
    (directData.mixedMaps[187]!.representative,
      directData.mixedMaps[187]!.pairNumbers,
      directData.mixedMaps[187]!.signs) =
        (3,mixedNumbers187,mixedSigns187) := by
  exact projection_of_list_query directData.mixedMaps 187
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers187,mixedSigns187) (by decide +kernel)

theorem mixed_representative_code187 : directData.mixedMaps[187]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers187 mixedSigns187 mixed_map_data_code187

theorem mixed_numbers_code187 : directData.mixedMaps[187]!.pairNumbers = mixedNumbers187 :=
  map_numbers_of_tuple _ 3 mixedNumbers187 mixedSigns187 mixed_map_data_code187

theorem mixed_signs_code187 : directData.mixedMaps[187]!.signs = mixedSigns187 :=
  map_signs_of_tuple _ 3 mixedNumbers187 mixedSigns187 mixed_map_data_code187

theorem mixed_dimension_code187 :
    ((mixedCoordinates directData).gram 187).dimension = 18 :=
  mixed_dimension_of_queries directData 187 3 18
    mixed_representative_code187 mixed_gram_dimension003

theorem mixed_shape_code187 :
    directData.mixedMaps[187]!.representative < 5 ∧
      directData.mixedMaps[187]!.signs.size = directData.mixedMaps[187]!.pairNumbers.size ∧
      directData.mixedMaps[187]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 187).dimension := by
  apply mixed_shape_of_queries directData 187 3 18
    mixed_representative_code187 (by decide)
  · rw [mixed_signs_code187]
    decide
  · rw [mixed_numbers_code187]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers188 : Array Nat := #[447, 1677, 1742]
def holoSigns188 : Array Int := #[1, 1, 1]

theorem holo_map_data_code188 :
    (directData.holoMaps[188]!.representative,
      directData.holoMaps[188]!.pairNumbers,
      directData.holoMaps[188]!.signs) =
        (4,holoNumbers188,holoSigns188) := by
  exact projection_of_list_query directData.holoMaps 188
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers188,holoSigns188) (by decide +kernel)

theorem holo_representative_code188 : directData.holoMaps[188]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers188 holoSigns188 holo_map_data_code188

theorem holo_numbers_code188 : directData.holoMaps[188]!.pairNumbers = holoNumbers188 :=
  map_numbers_of_tuple _ 4 holoNumbers188 holoSigns188 holo_map_data_code188

theorem holo_signs_code188 : directData.holoMaps[188]!.signs = holoSigns188 :=
  map_signs_of_tuple _ 4 holoNumbers188 holoSigns188 holo_map_data_code188

theorem holo_dimension_code188 :
    ((holoCoordinates directData).gram 188).dimension = 3 :=
  holo_dimension_of_queries directData 188 4 3
    holo_representative_code188 holo_gram_dimension004

theorem holo_shape_code188 :
    directData.holoMaps[188]!.representative < 5 ∧
      directData.holoMaps[188]!.signs.size = directData.holoMaps[188]!.pairNumbers.size ∧
      directData.holoMaps[188]!.pairNumbers.size =
        ((holoCoordinates directData).gram 188).dimension := by
  apply holo_shape_of_queries directData 188 4 3
    holo_representative_code188 (by decide)
  · rw [holo_signs_code188]
    decide
  · rw [holo_numbers_code188]
    decide
  · exact holo_gram_dimension004

def mixedNumbers188 : Array Nat := #[468, 2205, 2337, 3987, 4119, 4428]
def mixedSigns188 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code188 :
    (directData.mixedMaps[188]!.representative,
      directData.mixedMaps[188]!.pairNumbers,
      directData.mixedMaps[188]!.signs) =
        (4,mixedNumbers188,mixedSigns188) := by
  exact projection_of_list_query directData.mixedMaps 188
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers188,mixedSigns188) (by decide +kernel)

theorem mixed_representative_code188 : directData.mixedMaps[188]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers188 mixedSigns188 mixed_map_data_code188

theorem mixed_numbers_code188 : directData.mixedMaps[188]!.pairNumbers = mixedNumbers188 :=
  map_numbers_of_tuple _ 4 mixedNumbers188 mixedSigns188 mixed_map_data_code188

theorem mixed_signs_code188 : directData.mixedMaps[188]!.signs = mixedSigns188 :=
  map_signs_of_tuple _ 4 mixedNumbers188 mixedSigns188 mixed_map_data_code188

theorem mixed_dimension_code188 :
    ((mixedCoordinates directData).gram 188).dimension = 6 :=
  mixed_dimension_of_queries directData 188 4 6
    mixed_representative_code188 mixed_gram_dimension004

theorem mixed_shape_code188 :
    directData.mixedMaps[188]!.representative < 5 ∧
      directData.mixedMaps[188]!.signs.size = directData.mixedMaps[188]!.pairNumbers.size ∧
      directData.mixedMaps[188]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 188).dimension := by
  apply mixed_shape_of_queries directData 188 4 6
    mixed_representative_code188 (by decide)
  · rw [mixed_signs_code188]
    decide
  · rw [mixed_numbers_code188]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers189 : Array Nat := #[437, 1667, 1732]
def holoSigns189 : Array Int := #[1, 1, 1]

theorem holo_map_data_code189 :
    (directData.holoMaps[189]!.representative,
      directData.holoMaps[189]!.pairNumbers,
      directData.holoMaps[189]!.signs) =
        (4,holoNumbers189,holoSigns189) := by
  exact projection_of_list_query directData.holoMaps 189
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers189,holoSigns189) (by decide +kernel)

theorem holo_representative_code189 : directData.holoMaps[189]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers189 holoSigns189 holo_map_data_code189

theorem holo_numbers_code189 : directData.holoMaps[189]!.pairNumbers = holoNumbers189 :=
  map_numbers_of_tuple _ 4 holoNumbers189 holoSigns189 holo_map_data_code189

theorem holo_signs_code189 : directData.holoMaps[189]!.signs = holoSigns189 :=
  map_signs_of_tuple _ 4 holoNumbers189 holoSigns189 holo_map_data_code189

theorem holo_dimension_code189 :
    ((holoCoordinates directData).gram 189).dimension = 3 :=
  holo_dimension_of_queries directData 189 4 3
    holo_representative_code189 holo_gram_dimension004

theorem holo_shape_code189 :
    directData.holoMaps[189]!.representative < 5 ∧
      directData.holoMaps[189]!.signs.size = directData.holoMaps[189]!.pairNumbers.size ∧
      directData.holoMaps[189]!.pairNumbers.size =
        ((holoCoordinates directData).gram 189).dimension := by
  apply holo_shape_of_queries directData 189 4 3
    holo_representative_code189 (by decide)
  · rw [holo_signs_code189]
    decide
  · rw [holo_numbers_code189]
    decide
  · exact holo_gram_dimension004

def mixedNumbers189 : Array Nat := #[458, 2195, 2327, 3317, 3449, 3758]
def mixedSigns189 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code189 :
    (directData.mixedMaps[189]!.representative,
      directData.mixedMaps[189]!.pairNumbers,
      directData.mixedMaps[189]!.signs) =
        (4,mixedNumbers189,mixedSigns189) := by
  exact projection_of_list_query directData.mixedMaps 189
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers189,mixedSigns189) (by decide +kernel)

theorem mixed_representative_code189 : directData.mixedMaps[189]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers189 mixedSigns189 mixed_map_data_code189

theorem mixed_numbers_code189 : directData.mixedMaps[189]!.pairNumbers = mixedNumbers189 :=
  map_numbers_of_tuple _ 4 mixedNumbers189 mixedSigns189 mixed_map_data_code189

theorem mixed_signs_code189 : directData.mixedMaps[189]!.signs = mixedSigns189 :=
  map_signs_of_tuple _ 4 mixedNumbers189 mixedSigns189 mixed_map_data_code189

theorem mixed_dimension_code189 :
    ((mixedCoordinates directData).gram 189).dimension = 6 :=
  mixed_dimension_of_queries directData 189 4 6
    mixed_representative_code189 mixed_gram_dimension004

theorem mixed_shape_code189 :
    directData.mixedMaps[189]!.representative < 5 ∧
      directData.mixedMaps[189]!.signs.size = directData.mixedMaps[189]!.pairNumbers.size ∧
      directData.mixedMaps[189]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 189).dimension := by
  apply mixed_shape_of_queries directData 189 4 6
    mixed_representative_code189 (by decide)
  · rw [mixed_signs_code189]
    decide
  · rw [mixed_numbers_code189]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers190 : Array Nat := #[446, 1411, 1490]
def holoSigns190 : Array Int := #[1, 1, 1]

theorem holo_map_data_code190 :
    (directData.holoMaps[190]!.representative,
      directData.holoMaps[190]!.pairNumbers,
      directData.holoMaps[190]!.signs) =
        (4,holoNumbers190,holoSigns190) := by
  exact projection_of_list_query directData.holoMaps 190
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers190,holoSigns190) (by decide +kernel)

theorem holo_representative_code190 : directData.holoMaps[190]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers190 holoSigns190 holo_map_data_code190

theorem holo_numbers_code190 : directData.holoMaps[190]!.pairNumbers = holoNumbers190 :=
  map_numbers_of_tuple _ 4 holoNumbers190 holoSigns190 holo_map_data_code190

theorem holo_signs_code190 : directData.holoMaps[190]!.signs = holoSigns190 :=
  map_signs_of_tuple _ 4 holoNumbers190 holoSigns190 holo_map_data_code190

theorem holo_dimension_code190 :
    ((holoCoordinates directData).gram 190).dimension = 3 :=
  holo_dimension_of_queries directData 190 4 3
    holo_representative_code190 holo_gram_dimension004

theorem holo_shape_code190 :
    directData.holoMaps[190]!.representative < 5 ∧
      directData.holoMaps[190]!.signs.size = directData.holoMaps[190]!.pairNumbers.size ∧
      directData.holoMaps[190]!.pairNumbers.size =
        ((holoCoordinates directData).gram 190).dimension := by
  apply holo_shape_of_queries directData 190 4 3
    holo_representative_code190 (by decide)
  · rw [holo_signs_code190]
    decide
  · rw [holo_numbers_code190]
    decide
  · exact holo_gram_dimension004

def mixedNumbers190 : Array Nat := #[467, 1736, 1868, 3980, 4112, 4361]
def mixedSigns190 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code190 :
    (directData.mixedMaps[190]!.representative,
      directData.mixedMaps[190]!.pairNumbers,
      directData.mixedMaps[190]!.signs) =
        (4,mixedNumbers190,mixedSigns190) := by
  exact projection_of_list_query directData.mixedMaps 190
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers190,mixedSigns190) (by decide +kernel)

theorem mixed_representative_code190 : directData.mixedMaps[190]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers190 mixedSigns190 mixed_map_data_code190

theorem mixed_numbers_code190 : directData.mixedMaps[190]!.pairNumbers = mixedNumbers190 :=
  map_numbers_of_tuple _ 4 mixedNumbers190 mixedSigns190 mixed_map_data_code190

theorem mixed_signs_code190 : directData.mixedMaps[190]!.signs = mixedSigns190 :=
  map_signs_of_tuple _ 4 mixedNumbers190 mixedSigns190 mixed_map_data_code190

theorem mixed_dimension_code190 :
    ((mixedCoordinates directData).gram 190).dimension = 6 :=
  mixed_dimension_of_queries directData 190 4 6
    mixed_representative_code190 mixed_gram_dimension004

theorem mixed_shape_code190 :
    directData.mixedMaps[190]!.representative < 5 ∧
      directData.mixedMaps[190]!.signs.size = directData.mixedMaps[190]!.pairNumbers.size ∧
      directData.mixedMaps[190]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 190).dimension := by
  apply mixed_shape_of_queries directData 190 4 6
    mixed_representative_code190 (by decide)
  · rw [mixed_signs_code190]
    decide
  · rw [mixed_numbers_code190]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers191 : Array Nat := #[436, 1401, 1480]
def holoSigns191 : Array Int := #[1, 1, 1]

theorem holo_map_data_code191 :
    (directData.holoMaps[191]!.representative,
      directData.holoMaps[191]!.pairNumbers,
      directData.holoMaps[191]!.signs) =
        (4,holoNumbers191,holoSigns191) := by
  exact projection_of_list_query directData.holoMaps 191
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers191,holoSigns191) (by decide +kernel)

theorem holo_representative_code191 : directData.holoMaps[191]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers191 holoSigns191 holo_map_data_code191

theorem holo_numbers_code191 : directData.holoMaps[191]!.pairNumbers = holoNumbers191 :=
  map_numbers_of_tuple _ 4 holoNumbers191 holoSigns191 holo_map_data_code191

theorem holo_signs_code191 : directData.holoMaps[191]!.signs = holoSigns191 :=
  map_signs_of_tuple _ 4 holoNumbers191 holoSigns191 holo_map_data_code191

theorem holo_dimension_code191 :
    ((holoCoordinates directData).gram 191).dimension = 3 :=
  holo_dimension_of_queries directData 191 4 3
    holo_representative_code191 holo_gram_dimension004

theorem holo_shape_code191 :
    directData.holoMaps[191]!.representative < 5 ∧
      directData.holoMaps[191]!.signs.size = directData.holoMaps[191]!.pairNumbers.size ∧
      directData.holoMaps[191]!.pairNumbers.size =
        ((holoCoordinates directData).gram 191).dimension := by
  apply holo_shape_of_queries directData 191 4 3
    holo_representative_code191 (by decide)
  · rw [holo_signs_code191]
    decide
  · rw [holo_numbers_code191]
    decide
  · exact holo_gram_dimension004

def mixedNumbers191 : Array Nat := #[457, 1726, 1858, 3310, 3442, 3691]
def mixedSigns191 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code191 :
    (directData.mixedMaps[191]!.representative,
      directData.mixedMaps[191]!.pairNumbers,
      directData.mixedMaps[191]!.signs) =
        (4,mixedNumbers191,mixedSigns191) := by
  exact projection_of_list_query directData.mixedMaps 191
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers191,mixedSigns191) (by decide +kernel)

theorem mixed_representative_code191 : directData.mixedMaps[191]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers191 mixedSigns191 mixed_map_data_code191

theorem mixed_numbers_code191 : directData.mixedMaps[191]!.pairNumbers = mixedNumbers191 :=
  map_numbers_of_tuple _ 4 mixedNumbers191 mixedSigns191 mixed_map_data_code191

theorem mixed_signs_code191 : directData.mixedMaps[191]!.signs = mixedSigns191 :=
  map_signs_of_tuple _ 4 mixedNumbers191 mixedSigns191 mixed_map_data_code191

theorem mixed_dimension_code191 :
    ((mixedCoordinates directData).gram 191).dimension = 6 :=
  mixed_dimension_of_queries directData 191 4 6
    mixed_representative_code191 mixed_gram_dimension004

theorem mixed_shape_code191 :
    directData.mixedMaps[191]!.representative < 5 ∧
      directData.mixedMaps[191]!.signs.size = directData.mixedMaps[191]!.pairNumbers.size ∧
      directData.mixedMaps[191]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 191).dimension := by
  apply mixed_shape_of_queries directData 191 4 6
    mixed_representative_code191 (by decide)
  · rw [mixed_signs_code191]
    decide
  · rw [mixed_numbers_code191]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data
