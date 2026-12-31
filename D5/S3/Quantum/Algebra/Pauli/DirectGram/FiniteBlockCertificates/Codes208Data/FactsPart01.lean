/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/FactsPart01
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/FactsPart01.holo_map_data_code219
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers219 : Array Nat := #[887, 1088, 1270]
def holoSigns219 : Array Int := #[1, 1, 1]

theorem holo_map_data_code219 :
    (directData.holoMaps[219]!.representative,
      directData.holoMaps[219]!.pairNumbers,
      directData.holoMaps[219]!.signs) =
        (4,holoNumbers219,holoSigns219) := by
  exact projection_of_list_query directData.holoMaps 219
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers219,holoSigns219) (by decide +kernel)

theorem holo_representative_code219 : directData.holoMaps[219]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers219 holoSigns219 holo_map_data_code219

theorem holo_numbers_code219 : directData.holoMaps[219]!.pairNumbers = holoNumbers219 :=
  map_numbers_of_tuple _ 4 holoNumbers219 holoSigns219 holo_map_data_code219

theorem holo_signs_code219 : directData.holoMaps[219]!.signs = holoSigns219 :=
  map_signs_of_tuple _ 4 holoNumbers219 holoSigns219 holo_map_data_code219

theorem holo_dimension_code219 :
    ((holoCoordinates directData).gram 219).dimension = 3 :=
  holo_dimension_of_queries directData 219 4 3
    holo_representative_code219 holo_gram_dimension004

theorem holo_shape_code219 :
    directData.holoMaps[219]!.representative < 5 ∧
      directData.holoMaps[219]!.signs.size = directData.holoMaps[219]!.pairNumbers.size ∧
      directData.holoMaps[219]!.pairNumbers.size =
        ((holoCoordinates directData).gram 219).dimension := by
  apply holo_shape_of_queries directData 219 4 3
    holo_representative_code219 (by decide)
  · rw [holo_signs_code219]
    decide
  · rw [holo_numbers_code219]
    decide
  · exact holo_gram_dimension004

def mixedNumbers219 : Array Nat := #[992, 1259, 1523, 3305, 3569, 3632]
def mixedSigns219 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code219 :
    (directData.mixedMaps[219]!.representative,
      directData.mixedMaps[219]!.pairNumbers,
      directData.mixedMaps[219]!.signs) =
        (4,mixedNumbers219,mixedSigns219) := by
  exact projection_of_list_query directData.mixedMaps 219
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers219,mixedSigns219) (by decide +kernel)

theorem mixed_representative_code219 : directData.mixedMaps[219]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers219 mixedSigns219 mixed_map_data_code219

theorem mixed_numbers_code219 : directData.mixedMaps[219]!.pairNumbers = mixedNumbers219 :=
  map_numbers_of_tuple _ 4 mixedNumbers219 mixedSigns219 mixed_map_data_code219

theorem mixed_signs_code219 : directData.mixedMaps[219]!.signs = mixedSigns219 :=
  map_signs_of_tuple _ 4 mixedNumbers219 mixedSigns219 mixed_map_data_code219

theorem mixed_dimension_code219 :
    ((mixedCoordinates directData).gram 219).dimension = 6 :=
  mixed_dimension_of_queries directData 219 4 6
    mixed_representative_code219 mixed_gram_dimension004

theorem mixed_shape_code219 :
    directData.mixedMaps[219]!.representative < 5 ∧
      directData.mixedMaps[219]!.signs.size = directData.mixedMaps[219]!.pairNumbers.size ∧
      directData.mixedMaps[219]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 219).dimension := by
  apply mixed_shape_of_queries directData 219 4 6
    mixed_representative_code219 (by decide)
  · rw [mixed_signs_code219]
    decide
  · rw [mixed_numbers_code219]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers220 : Array Nat := #[193, 559, 672, 618, 729, 444, 894, 1960, 1885]
def holoSigns220 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code220 :
    (directData.holoMaps[220]!.representative,
      directData.holoMaps[220]!.pairNumbers,
      directData.holoMaps[220]!.signs) =
        (3,holoNumbers220,holoSigns220) := by
  exact projection_of_list_query directData.holoMaps 220
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers220,holoSigns220) (by decide +kernel)

theorem holo_representative_code220 : directData.holoMaps[220]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers220 holoSigns220 holo_map_data_code220

theorem holo_numbers_code220 : directData.holoMaps[220]!.pairNumbers = holoNumbers220 :=
  map_numbers_of_tuple _ 3 holoNumbers220 holoSigns220 holo_map_data_code220

theorem holo_signs_code220 : directData.holoMaps[220]!.signs = holoSigns220 :=
  map_signs_of_tuple _ 3 holoNumbers220 holoSigns220 holo_map_data_code220

theorem holo_dimension_code220 :
    ((holoCoordinates directData).gram 220).dimension = 9 :=
  holo_dimension_of_queries directData 220 3 9
    holo_representative_code220 holo_gram_dimension003

theorem holo_shape_code220 :
    directData.holoMaps[220]!.representative < 5 ∧
      directData.holoMaps[220]!.signs.size = directData.holoMaps[220]!.pairNumbers.size ∧
      directData.holoMaps[220]!.pairNumbers.size =
        ((holoCoordinates directData).gram 220).dimension := by
  apply holo_shape_of_queries directData 220 3 9
    holo_representative_code220 (by decide)
  · rw [holo_signs_code220]
    decide
  · rw [holo_numbers_code220]
    decide
  · exact holo_gram_dimension003

def mixedNumbers220 : Array Nat := #[196, 595, 727, 663, 795, 465, 999, 3829, 3961, 3897, 4029, 4156, 4101, 4227, 3325, 3523, 2665, 2863]
def mixedSigns220 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code220 :
    (directData.mixedMaps[220]!.representative,
      directData.mixedMaps[220]!.pairNumbers,
      directData.mixedMaps[220]!.signs) =
        (3,mixedNumbers220,mixedSigns220) := by
  exact projection_of_list_query directData.mixedMaps 220
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers220,mixedSigns220) (by decide +kernel)

theorem mixed_representative_code220 : directData.mixedMaps[220]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers220 mixedSigns220 mixed_map_data_code220

theorem mixed_numbers_code220 : directData.mixedMaps[220]!.pairNumbers = mixedNumbers220 :=
  map_numbers_of_tuple _ 3 mixedNumbers220 mixedSigns220 mixed_map_data_code220

theorem mixed_signs_code220 : directData.mixedMaps[220]!.signs = mixedSigns220 :=
  map_signs_of_tuple _ 3 mixedNumbers220 mixedSigns220 mixed_map_data_code220

theorem mixed_dimension_code220 :
    ((mixedCoordinates directData).gram 220).dimension = 18 :=
  mixed_dimension_of_queries directData 220 3 18
    mixed_representative_code220 mixed_gram_dimension003

theorem mixed_shape_code220 :
    directData.mixedMaps[220]!.representative < 5 ∧
      directData.mixedMaps[220]!.signs.size = directData.mixedMaps[220]!.pairNumbers.size ∧
      directData.mixedMaps[220]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 220).dimension := by
  apply mixed_shape_of_queries directData 220 3 18
    mixed_representative_code220 (by decide)
  · rw [mixed_signs_code220]
    decide
  · rw [mixed_numbers_code220]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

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

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers222 : Array Nat := #[679, 1097, 1235]
def holoSigns222 : Array Int := #[1, 1, 1]

theorem holo_map_data_code222 :
    (directData.holoMaps[222]!.representative,
      directData.holoMaps[222]!.pairNumbers,
      directData.holoMaps[222]!.signs) =
        (4,holoNumbers222,holoSigns222) := by
  exact projection_of_list_query directData.holoMaps 222
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers222,holoSigns222) (by decide +kernel)

theorem holo_representative_code222 : directData.holoMaps[222]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers222 holoSigns222 holo_map_data_code222

theorem holo_numbers_code222 : directData.holoMaps[222]!.pairNumbers = holoNumbers222 :=
  map_numbers_of_tuple _ 4 holoNumbers222 holoSigns222 holo_map_data_code222

theorem holo_signs_code222 : directData.holoMaps[222]!.signs = holoSigns222 :=
  map_signs_of_tuple _ 4 holoNumbers222 holoSigns222 holo_map_data_code222

theorem holo_dimension_code222 :
    ((holoCoordinates directData).gram 222).dimension = 3 :=
  holo_dimension_of_queries directData 222 4 3
    holo_representative_code222 holo_gram_dimension004

theorem holo_shape_code222 :
    directData.holoMaps[222]!.representative < 5 ∧
      directData.holoMaps[222]!.signs.size = directData.holoMaps[222]!.pairNumbers.size ∧
      directData.holoMaps[222]!.pairNumbers.size =
        ((holoCoordinates directData).gram 222).dimension := by
  apply holo_shape_of_queries directData 222 4 3
    holo_representative_code222 (by decide)
  · rw [holo_signs_code222]
    decide
  · rw [holo_numbers_code222]
    decide
  · exact holo_gram_dimension004

def mixedNumbers222 : Array Nat := #[734, 1268, 1466, 3974, 4172, 4298]
def mixedSigns222 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code222 :
    (directData.mixedMaps[222]!.representative,
      directData.mixedMaps[222]!.pairNumbers,
      directData.mixedMaps[222]!.signs) =
        (4,mixedNumbers222,mixedSigns222) := by
  exact projection_of_list_query directData.mixedMaps 222
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers222,mixedSigns222) (by decide +kernel)

theorem mixed_representative_code222 : directData.mixedMaps[222]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers222 mixedSigns222 mixed_map_data_code222

theorem mixed_numbers_code222 : directData.mixedMaps[222]!.pairNumbers = mixedNumbers222 :=
  map_numbers_of_tuple _ 4 mixedNumbers222 mixedSigns222 mixed_map_data_code222

theorem mixed_signs_code222 : directData.mixedMaps[222]!.signs = mixedSigns222 :=
  map_signs_of_tuple _ 4 mixedNumbers222 mixedSigns222 mixed_map_data_code222

theorem mixed_dimension_code222 :
    ((mixedCoordinates directData).gram 222).dimension = 6 :=
  mixed_dimension_of_queries directData 222 4 6
    mixed_representative_code222 mixed_gram_dimension004

theorem mixed_shape_code222 :
    directData.mixedMaps[222]!.representative < 5 ∧
      directData.mixedMaps[222]!.signs.size = directData.mixedMaps[222]!.pairNumbers.size ∧
      directData.mixedMaps[222]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 222).dimension := by
  apply mixed_shape_of_queries directData 222 4 6
    mixed_representative_code222 (by decide)
  · rw [mixed_signs_code222]
    decide
  · rw [mixed_numbers_code222]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers223 : Array Nat := #[669, 1087, 1225]
def holoSigns223 : Array Int := #[1, 1, 1]

theorem holo_map_data_code223 :
    (directData.holoMaps[223]!.representative,
      directData.holoMaps[223]!.pairNumbers,
      directData.holoMaps[223]!.signs) =
        (4,holoNumbers223,holoSigns223) := by
  exact projection_of_list_query directData.holoMaps 223
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers223,holoSigns223) (by decide +kernel)

theorem holo_representative_code223 : directData.holoMaps[223]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers223 holoSigns223 holo_map_data_code223

theorem holo_numbers_code223 : directData.holoMaps[223]!.pairNumbers = holoNumbers223 :=
  map_numbers_of_tuple _ 4 holoNumbers223 holoSigns223 holo_map_data_code223

theorem holo_signs_code223 : directData.holoMaps[223]!.signs = holoSigns223 :=
  map_signs_of_tuple _ 4 holoNumbers223 holoSigns223 holo_map_data_code223

theorem holo_dimension_code223 :
    ((holoCoordinates directData).gram 223).dimension = 3 :=
  holo_dimension_of_queries directData 223 4 3
    holo_representative_code223 holo_gram_dimension004

theorem holo_shape_code223 :
    directData.holoMaps[223]!.representative < 5 ∧
      directData.holoMaps[223]!.signs.size = directData.holoMaps[223]!.pairNumbers.size ∧
      directData.holoMaps[223]!.pairNumbers.size =
        ((holoCoordinates directData).gram 223).dimension := by
  apply holo_shape_of_queries directData 223 4 3
    holo_representative_code223 (by decide)
  · rw [holo_signs_code223]
    decide
  · rw [holo_numbers_code223]
    decide
  · exact holo_gram_dimension004

def mixedNumbers223 : Array Nat := #[724, 1258, 1456, 3304, 3502, 3628]
def mixedSigns223 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code223 :
    (directData.mixedMaps[223]!.representative,
      directData.mixedMaps[223]!.pairNumbers,
      directData.mixedMaps[223]!.signs) =
        (4,mixedNumbers223,mixedSigns223) := by
  exact projection_of_list_query directData.mixedMaps 223
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers223,mixedSigns223) (by decide +kernel)

theorem mixed_representative_code223 : directData.mixedMaps[223]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers223 mixedSigns223 mixed_map_data_code223

theorem mixed_numbers_code223 : directData.mixedMaps[223]!.pairNumbers = mixedNumbers223 :=
  map_numbers_of_tuple _ 4 mixedNumbers223 mixedSigns223 mixed_map_data_code223

theorem mixed_signs_code223 : directData.mixedMaps[223]!.signs = mixedSigns223 :=
  map_signs_of_tuple _ 4 mixedNumbers223 mixedSigns223 mixed_map_data_code223

theorem mixed_dimension_code223 :
    ((mixedCoordinates directData).gram 223).dimension = 6 :=
  mixed_dimension_of_queries directData 223 4 6
    mixed_representative_code223 mixed_gram_dimension004

theorem mixed_shape_code223 :
    directData.mixedMaps[223]!.representative < 5 ∧
      directData.mixedMaps[223]!.signs.size = directData.mixedMaps[223]!.pairNumbers.size ∧
      directData.mixedMaps[223]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 223).dimension := by
  apply mixed_shape_of_queries directData 223 4 6
    mixed_representative_code223 (by decide)
  · rw [mixed_signs_code223]
    decide
  · rw [mixed_numbers_code223]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data
