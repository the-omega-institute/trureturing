/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/FactsPart01
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/FactsPart01.holo_map_data_code171
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers171 : Array Nat := #[176, 1304, 1387, 1348, 1429, 1081, 1660, 2123, 2204]
def holoSigns171 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code171 :
    (directData.holoMaps[171]!.representative,
      directData.holoMaps[171]!.pairNumbers,
      directData.holoMaps[171]!.signs) =
        (3,holoNumbers171,holoSigns171) := by
  exact projection_of_list_query directData.holoMaps 171
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers171,holoSigns171) (by decide +kernel)

theorem holo_representative_code171 : directData.holoMaps[171]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers171 holoSigns171 holo_map_data_code171

theorem holo_numbers_code171 : directData.holoMaps[171]!.pairNumbers = holoNumbers171 :=
  map_numbers_of_tuple _ 3 holoNumbers171 holoSigns171 holo_map_data_code171

theorem holo_signs_code171 : directData.holoMaps[171]!.signs = holoSigns171 :=
  map_signs_of_tuple _ 3 holoNumbers171 holoSigns171 holo_map_data_code171

theorem holo_dimension_code171 :
    ((holoCoordinates directData).gram 171).dimension = 9 :=
  holo_dimension_of_queries directData 171 3 9
    holo_representative_code171 holo_gram_dimension003

theorem holo_shape_code171 :
    directData.holoMaps[171]!.representative < 5 ∧
      directData.holoMaps[171]!.signs.size = directData.holoMaps[171]!.pairNumbers.size ∧
      directData.holoMaps[171]!.pairNumbers.size =
        ((holoCoordinates directData).gram 171).dimension := by
  apply holo_shape_of_queries directData 171 3 9
    holo_representative_code171 (by decide)
  · rw [holo_signs_code171]
    decide
  · rw [holo_numbers_code171]
    decide
  · exact holo_gram_dimension003

def mixedNumbers171 : Array Nat := #[179, 1580, 1712, 1648, 1780, 1252, 2188, 2504, 2636, 2572, 2704, 3017, 2980, 3100, 3348, 3744, 4008, 4404]
def mixedSigns171 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), 1, 1, 1, 1]

theorem mixed_map_data_code171 :
    (directData.mixedMaps[171]!.representative,
      directData.mixedMaps[171]!.pairNumbers,
      directData.mixedMaps[171]!.signs) =
        (3,mixedNumbers171,mixedSigns171) := by
  exact projection_of_list_query directData.mixedMaps 171
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers171,mixedSigns171) (by decide +kernel)

theorem mixed_representative_code171 : directData.mixedMaps[171]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers171 mixedSigns171 mixed_map_data_code171

theorem mixed_numbers_code171 : directData.mixedMaps[171]!.pairNumbers = mixedNumbers171 :=
  map_numbers_of_tuple _ 3 mixedNumbers171 mixedSigns171 mixed_map_data_code171

theorem mixed_signs_code171 : directData.mixedMaps[171]!.signs = mixedSigns171 :=
  map_signs_of_tuple _ 3 mixedNumbers171 mixedSigns171 mixed_map_data_code171

theorem mixed_dimension_code171 :
    ((mixedCoordinates directData).gram 171).dimension = 18 :=
  mixed_dimension_of_queries directData 171 3 18
    mixed_representative_code171 mixed_gram_dimension003

theorem mixed_shape_code171 :
    directData.mixedMaps[171]!.representative < 5 ∧
      directData.mixedMaps[171]!.signs.size = directData.mixedMaps[171]!.pairNumbers.size ∧
      directData.mixedMaps[171]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 171).dimension := by
  apply mixed_shape_of_queries directData 171 3 18
    mixed_representative_code171 (by decide)
  · rw [mixed_signs_code171]
    decide
  · rw [mixed_numbers_code171]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers172 : Array Nat := #[165, 290, 411, 353, 472, 651, 868, 1155, 1062]
def holoSigns172 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem holo_map_data_code172 :
    (directData.holoMaps[172]!.representative,
      directData.holoMaps[172]!.pairNumbers,
      directData.holoMaps[172]!.signs) =
        (3,holoNumbers172,holoSigns172) := by
  exact projection_of_list_query directData.holoMaps 172
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers172,holoSigns172) (by decide +kernel)

theorem holo_representative_code172 : directData.holoMaps[172]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers172 holoSigns172 holo_map_data_code172

theorem holo_numbers_code172 : directData.holoMaps[172]!.pairNumbers = holoNumbers172 :=
  map_numbers_of_tuple _ 3 holoNumbers172 holoSigns172 holo_map_data_code172

theorem holo_signs_code172 : directData.holoMaps[172]!.signs = holoSigns172 :=
  map_signs_of_tuple _ 3 holoNumbers172 holoSigns172 holo_map_data_code172

theorem holo_dimension_code172 :
    ((holoCoordinates directData).gram 172).dimension = 9 :=
  holo_dimension_of_queries directData 172 3 9
    holo_representative_code172 holo_gram_dimension003

theorem holo_shape_code172 :
    directData.holoMaps[172]!.representative < 5 ∧
      directData.holoMaps[172]!.signs.size = directData.holoMaps[172]!.pairNumbers.size ∧
      directData.holoMaps[172]!.pairNumbers.size =
        ((holoCoordinates directData).gram 172).dimension := by
  apply holo_shape_of_queries directData 172 3 9
    holo_representative_code172 (by decide)
  · rw [holo_signs_code172]
    decide
  · rw [holo_numbers_code172]
    decide
  · exact holo_gram_dimension003

def mixedNumbers172 : Array Nat := #[168, 300, 432, 368, 500, 706, 973, 2016, 2148, 2084, 2216, 2280, 2359, 2422, 1695, 1827, 1233, 1365]
def mixedSigns172 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1, (-1), (-1), 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code172 :
    (directData.mixedMaps[172]!.representative,
      directData.mixedMaps[172]!.pairNumbers,
      directData.mixedMaps[172]!.signs) =
        (3,mixedNumbers172,mixedSigns172) := by
  exact projection_of_list_query directData.mixedMaps 172
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers172,mixedSigns172) (by decide +kernel)

theorem mixed_representative_code172 : directData.mixedMaps[172]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers172 mixedSigns172 mixed_map_data_code172

theorem mixed_numbers_code172 : directData.mixedMaps[172]!.pairNumbers = mixedNumbers172 :=
  map_numbers_of_tuple _ 3 mixedNumbers172 mixedSigns172 mixed_map_data_code172

theorem mixed_signs_code172 : directData.mixedMaps[172]!.signs = mixedSigns172 :=
  map_signs_of_tuple _ 3 mixedNumbers172 mixedSigns172 mixed_map_data_code172

theorem mixed_dimension_code172 :
    ((mixedCoordinates directData).gram 172).dimension = 18 :=
  mixed_dimension_of_queries directData 172 3 18
    mixed_representative_code172 mixed_gram_dimension003

theorem mixed_shape_code172 :
    directData.mixedMaps[172]!.representative < 5 ∧
      directData.mixedMaps[172]!.signs.size = directData.mixedMaps[172]!.pairNumbers.size ∧
      directData.mixedMaps[172]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 172).dimension := by
  apply mixed_shape_of_queries directData 172 3 18
    mixed_representative_code172 (by decide)
  · rw [mixed_signs_code172]
    decide
  · rw [mixed_numbers_code172]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers173 : Array Nat := #[427, 1657, 1722]
def holoSigns173 : Array Int := #[1, 1, 1]

theorem holo_map_data_code173 :
    (directData.holoMaps[173]!.representative,
      directData.holoMaps[173]!.pairNumbers,
      directData.holoMaps[173]!.signs) =
        (4,holoNumbers173,holoSigns173) := by
  exact projection_of_list_query directData.holoMaps 173
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers173,holoSigns173) (by decide +kernel)

theorem holo_representative_code173 : directData.holoMaps[173]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers173 holoSigns173 holo_map_data_code173

theorem holo_numbers_code173 : directData.holoMaps[173]!.pairNumbers = holoNumbers173 :=
  map_numbers_of_tuple _ 4 holoNumbers173 holoSigns173 holo_map_data_code173

theorem holo_signs_code173 : directData.holoMaps[173]!.signs = holoSigns173 :=
  map_signs_of_tuple _ 4 holoNumbers173 holoSigns173 holo_map_data_code173

theorem holo_dimension_code173 :
    ((holoCoordinates directData).gram 173).dimension = 3 :=
  holo_dimension_of_queries directData 173 4 3
    holo_representative_code173 holo_gram_dimension004

theorem holo_shape_code173 :
    directData.holoMaps[173]!.representative < 5 ∧
      directData.holoMaps[173]!.signs.size = directData.holoMaps[173]!.pairNumbers.size ∧
      directData.holoMaps[173]!.pairNumbers.size =
        ((holoCoordinates directData).gram 173).dimension := by
  apply holo_shape_of_queries directData 173 4 3
    holo_representative_code173 (by decide)
  · rw [holo_signs_code173]
    decide
  · rw [holo_numbers_code173]
    decide
  · exact holo_gram_dimension004

def mixedNumbers173 : Array Nat := #[448, 2185, 2317, 2647, 2779, 3088]
def mixedSigns173 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code173 :
    (directData.mixedMaps[173]!.representative,
      directData.mixedMaps[173]!.pairNumbers,
      directData.mixedMaps[173]!.signs) =
        (4,mixedNumbers173,mixedSigns173) := by
  exact projection_of_list_query directData.mixedMaps 173
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers173,mixedSigns173) (by decide +kernel)

theorem mixed_representative_code173 : directData.mixedMaps[173]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers173 mixedSigns173 mixed_map_data_code173

theorem mixed_numbers_code173 : directData.mixedMaps[173]!.pairNumbers = mixedNumbers173 :=
  map_numbers_of_tuple _ 4 mixedNumbers173 mixedSigns173 mixed_map_data_code173

theorem mixed_signs_code173 : directData.mixedMaps[173]!.signs = mixedSigns173 :=
  map_signs_of_tuple _ 4 mixedNumbers173 mixedSigns173 mixed_map_data_code173

theorem mixed_dimension_code173 :
    ((mixedCoordinates directData).gram 173).dimension = 6 :=
  mixed_dimension_of_queries directData 173 4 6
    mixed_representative_code173 mixed_gram_dimension004

theorem mixed_shape_code173 :
    directData.mixedMaps[173]!.representative < 5 ∧
      directData.mixedMaps[173]!.signs.size = directData.mixedMaps[173]!.pairNumbers.size ∧
      directData.mixedMaps[173]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 173).dimension := by
  apply mixed_shape_of_queries directData 173 4 6
    mixed_representative_code173 (by decide)
  · rw [mixed_signs_code173]
    decide
  · rw [mixed_numbers_code173]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers174 : Array Nat := #[158, 283, 404, 346, 465, 644, 861, 1069, 1162]
def holoSigns174 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem holo_map_data_code174 :
    (directData.holoMaps[174]!.representative,
      directData.holoMaps[174]!.pairNumbers,
      directData.holoMaps[174]!.signs) =
        (3,holoNumbers174,holoSigns174) := by
  exact projection_of_list_query directData.holoMaps 174
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers174,holoSigns174) (by decide +kernel)

theorem holo_representative_code174 : directData.holoMaps[174]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers174 holoSigns174 holo_map_data_code174

theorem holo_numbers_code174 : directData.holoMaps[174]!.pairNumbers = holoNumbers174 :=
  map_numbers_of_tuple _ 3 holoNumbers174 holoSigns174 holo_map_data_code174

theorem holo_signs_code174 : directData.holoMaps[174]!.signs = holoSigns174 :=
  map_signs_of_tuple _ 3 holoNumbers174 holoSigns174 holo_map_data_code174

theorem holo_dimension_code174 :
    ((holoCoordinates directData).gram 174).dimension = 9 :=
  holo_dimension_of_queries directData 174 3 9
    holo_representative_code174 holo_gram_dimension003

theorem holo_shape_code174 :
    directData.holoMaps[174]!.representative < 5 ∧
      directData.holoMaps[174]!.signs.size = directData.holoMaps[174]!.pairNumbers.size ∧
      directData.holoMaps[174]!.pairNumbers.size =
        ((holoCoordinates directData).gram 174).dimension := by
  apply holo_shape_of_queries directData 174 3 9
    holo_representative_code174 (by decide)
  · rw [holo_signs_code174]
    decide
  · rw [holo_numbers_code174]
    decide
  · exact holo_gram_dimension003

def mixedNumbers174 : Array Nat := #[161, 293, 425, 361, 493, 699, 966, 1547, 1679, 1615, 1747, 1811, 1890, 1953, 1240, 1372, 2164, 2296]
def mixedSigns174 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1, (-1), (-1), 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code174 :
    (directData.mixedMaps[174]!.representative,
      directData.mixedMaps[174]!.pairNumbers,
      directData.mixedMaps[174]!.signs) =
        (3,mixedNumbers174,mixedSigns174) := by
  exact projection_of_list_query directData.mixedMaps 174
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers174,mixedSigns174) (by decide +kernel)

theorem mixed_representative_code174 : directData.mixedMaps[174]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers174 mixedSigns174 mixed_map_data_code174

theorem mixed_numbers_code174 : directData.mixedMaps[174]!.pairNumbers = mixedNumbers174 :=
  map_numbers_of_tuple _ 3 mixedNumbers174 mixedSigns174 mixed_map_data_code174

theorem mixed_signs_code174 : directData.mixedMaps[174]!.signs = mixedSigns174 :=
  map_signs_of_tuple _ 3 mixedNumbers174 mixedSigns174 mixed_map_data_code174

theorem mixed_dimension_code174 :
    ((mixedCoordinates directData).gram 174).dimension = 18 :=
  mixed_dimension_of_queries directData 174 3 18
    mixed_representative_code174 mixed_gram_dimension003

theorem mixed_shape_code174 :
    directData.mixedMaps[174]!.representative < 5 ∧
      directData.mixedMaps[174]!.signs.size = directData.mixedMaps[174]!.pairNumbers.size ∧
      directData.mixedMaps[174]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 174).dimension := by
  apply mixed_shape_of_queries directData 174 3 18
    mixed_representative_code174 (by decide)
  · rw [mixed_signs_code174]
    decide
  · rw [mixed_numbers_code174]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers175 : Array Nat := #[426, 1391, 1470]
def holoSigns175 : Array Int := #[1, 1, 1]

theorem holo_map_data_code175 :
    (directData.holoMaps[175]!.representative,
      directData.holoMaps[175]!.pairNumbers,
      directData.holoMaps[175]!.signs) =
        (4,holoNumbers175,holoSigns175) := by
  exact projection_of_list_query directData.holoMaps 175
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers175,holoSigns175) (by decide +kernel)

theorem holo_representative_code175 : directData.holoMaps[175]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers175 holoSigns175 holo_map_data_code175

theorem holo_numbers_code175 : directData.holoMaps[175]!.pairNumbers = holoNumbers175 :=
  map_numbers_of_tuple _ 4 holoNumbers175 holoSigns175 holo_map_data_code175

theorem holo_signs_code175 : directData.holoMaps[175]!.signs = holoSigns175 :=
  map_signs_of_tuple _ 4 holoNumbers175 holoSigns175 holo_map_data_code175

theorem holo_dimension_code175 :
    ((holoCoordinates directData).gram 175).dimension = 3 :=
  holo_dimension_of_queries directData 175 4 3
    holo_representative_code175 holo_gram_dimension004

theorem holo_shape_code175 :
    directData.holoMaps[175]!.representative < 5 ∧
      directData.holoMaps[175]!.signs.size = directData.holoMaps[175]!.pairNumbers.size ∧
      directData.holoMaps[175]!.pairNumbers.size =
        ((holoCoordinates directData).gram 175).dimension := by
  apply holo_shape_of_queries directData 175 4 3
    holo_representative_code175 (by decide)
  · rw [holo_signs_code175]
    decide
  · rw [holo_numbers_code175]
    decide
  · exact holo_gram_dimension004

def mixedNumbers175 : Array Nat := #[447, 1716, 1848, 2640, 2772, 3021]
def mixedSigns175 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code175 :
    (directData.mixedMaps[175]!.representative,
      directData.mixedMaps[175]!.pairNumbers,
      directData.mixedMaps[175]!.signs) =
        (4,mixedNumbers175,mixedSigns175) := by
  exact projection_of_list_query directData.mixedMaps 175
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers175,mixedSigns175) (by decide +kernel)

theorem mixed_representative_code175 : directData.mixedMaps[175]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers175 mixedSigns175 mixed_map_data_code175

theorem mixed_numbers_code175 : directData.mixedMaps[175]!.pairNumbers = mixedNumbers175 :=
  map_numbers_of_tuple _ 4 mixedNumbers175 mixedSigns175 mixed_map_data_code175

theorem mixed_signs_code175 : directData.mixedMaps[175]!.signs = mixedSigns175 :=
  map_signs_of_tuple _ 4 mixedNumbers175 mixedSigns175 mixed_map_data_code175

theorem mixed_dimension_code175 :
    ((mixedCoordinates directData).gram 175).dimension = 6 :=
  mixed_dimension_of_queries directData 175 4 6
    mixed_representative_code175 mixed_gram_dimension004

theorem mixed_shape_code175 :
    directData.mixedMaps[175]!.representative < 5 ∧
      directData.mixedMaps[175]!.signs.size = directData.mixedMaps[175]!.pairNumbers.size ∧
      directData.mixedMaps[175]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 175).dimension := by
  apply mixed_shape_of_queries directData 175 4 6
    mixed_representative_code175 (by decide)
  · rw [mixed_signs_code175]
    decide
  · rw [mixed_numbers_code175]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data
