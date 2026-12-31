/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/FactsPart01
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/FactsPart01.holo_map_data_code027
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers027 : Array Nat := #[120, 984, 1033, 1085, 1132, 1364, 1636, 1869, 2016]
def holoSigns027 : Array Int := #[1, 1, 1, 1, 1, 1, 1, (-1), (-1)]

theorem holo_map_data_code027 :
    (directData.holoMaps[27]!.representative,
      directData.holoMaps[27]!.pairNumbers,
      directData.holoMaps[27]!.signs) =
        (3,holoNumbers027,holoSigns027) := by
  exact projection_of_list_query directData.holoMaps 27
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers027,holoSigns027) (by decide +kernel)

theorem holo_representative_code027 : directData.holoMaps[27]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers027 holoSigns027 holo_map_data_code027

theorem holo_numbers_code027 : directData.holoMaps[27]!.pairNumbers = holoNumbers027 :=
  map_numbers_of_tuple _ 3 holoNumbers027 holoSigns027 holo_map_data_code027

theorem holo_signs_code027 : directData.holoMaps[27]!.signs = holoSigns027 :=
  map_signs_of_tuple _ 3 holoNumbers027 holoSigns027 holo_map_data_code027

theorem holo_dimension_code027 :
    ((holoCoordinates directData).gram 27).dimension = 9 :=
  holo_dimension_of_queries directData 27 3 9
    holo_representative_code027 holo_gram_dimension003

theorem holo_shape_code027 :
    directData.holoMaps[27]!.representative < 5 ∧
      directData.holoMaps[27]!.signs.size = directData.holoMaps[27]!.pairNumbers.size ∧
      directData.holoMaps[27]!.pairNumbers.size =
        ((holoCoordinates directData).gram 27).dimension := by
  apply holo_shape_of_queries directData 27 3 9
    holo_representative_code027 (by decide)
  · rw [holo_signs_code027]
    decide
  · rw [holo_numbers_code027]
    decide
  · exact holo_gram_dimension003

def mixedNumbers027 : Array Nat := #[121, 1120, 1186, 1256, 1322, 1664, 2132, 3166, 3232, 3302, 3368, 3619, 3716, 3776, 2610, 3006, 3930, 4326]
def mixedSigns027 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code027 :
    (directData.mixedMaps[27]!.representative,
      directData.mixedMaps[27]!.pairNumbers,
      directData.mixedMaps[27]!.signs) =
        (3,mixedNumbers027,mixedSigns027) := by
  exact projection_of_list_query directData.mixedMaps 27
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers027,mixedSigns027) (by decide +kernel)

theorem mixed_representative_code027 : directData.mixedMaps[27]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers027 mixedSigns027 mixed_map_data_code027

theorem mixed_numbers_code027 : directData.mixedMaps[27]!.pairNumbers = mixedNumbers027 :=
  map_numbers_of_tuple _ 3 mixedNumbers027 mixedSigns027 mixed_map_data_code027

theorem mixed_signs_code027 : directData.mixedMaps[27]!.signs = mixedSigns027 :=
  map_signs_of_tuple _ 3 mixedNumbers027 mixedSigns027 mixed_map_data_code027

theorem mixed_dimension_code027 :
    ((mixedCoordinates directData).gram 27).dimension = 18 :=
  mixed_dimension_of_queries directData 27 3 18
    mixed_representative_code027 mixed_gram_dimension003

theorem mixed_shape_code027 :
    directData.mixedMaps[27]!.representative < 5 ∧
      directData.mixedMaps[27]!.signs.size = directData.mixedMaps[27]!.pairNumbers.size ∧
      directData.mixedMaps[27]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 27).dimension := by
  apply mixed_shape_of_queries directData 27 3 18
    mixed_representative_code027 (by decide)
  · rw [mixed_signs_code027]
    decide
  · rw [mixed_numbers_code027]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers028 : Array Nat := #[127, 316, 377, 441, 500, 621, 842, 1934, 1856]
def holoSigns028 : Array Int := #[1, 1, 1, 1, 1, 1, 1, (-1), (-1)]

theorem holo_map_data_code028 :
    (directData.holoMaps[28]!.representative,
      directData.holoMaps[28]!.pairNumbers,
      directData.holoMaps[28]!.signs) =
        (3,holoNumbers028,holoSigns028) := by
  exact projection_of_list_query directData.holoMaps 28
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers028,holoSigns028) (by decide +kernel)

theorem holo_representative_code028 : directData.holoMaps[28]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers028 holoSigns028 holo_map_data_code028

theorem holo_numbers_code028 : directData.holoMaps[28]!.pairNumbers = holoNumbers028 :=
  map_numbers_of_tuple _ 3 holoNumbers028 holoSigns028 holo_map_data_code028

theorem holo_signs_code028 : directData.holoMaps[28]!.signs = holoSigns028 :=
  map_signs_of_tuple _ 3 holoNumbers028 holoSigns028 holo_map_data_code028

theorem holo_dimension_code028 :
    ((holoCoordinates directData).gram 28).dimension = 9 :=
  holo_dimension_of_queries directData 28 3 9
    holo_representative_code028 holo_gram_dimension003

theorem holo_shape_code028 :
    directData.holoMaps[28]!.representative < 5 ∧
      directData.holoMaps[28]!.signs.size = directData.holoMaps[28]!.pairNumbers.size ∧
      directData.holoMaps[28]!.pairNumbers.size =
        ((holoCoordinates directData).gram 28).dimension := by
  apply holo_shape_of_queries directData 28 3 9
    holo_representative_code028 (by decide)
  · rw [holo_signs_code028]
    decide
  · rw [holo_numbers_code028]
    decide
  · exact holo_gram_dimension003

def mixedNumbers028 : Array Nat := #[128, 326, 392, 462, 528, 666, 933, 3824, 3890, 3960, 4026, 4088, 4167, 4230, 3257, 3455, 2597, 2795]
def mixedSigns028 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code028 :
    (directData.mixedMaps[28]!.representative,
      directData.mixedMaps[28]!.pairNumbers,
      directData.mixedMaps[28]!.signs) =
        (3,mixedNumbers028,mixedSigns028) := by
  exact projection_of_list_query directData.mixedMaps 28
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers028,mixedSigns028) (by decide +kernel)

theorem mixed_representative_code028 : directData.mixedMaps[28]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers028 mixedSigns028 mixed_map_data_code028

theorem mixed_numbers_code028 : directData.mixedMaps[28]!.pairNumbers = mixedNumbers028 :=
  map_numbers_of_tuple _ 3 mixedNumbers028 mixedSigns028 mixed_map_data_code028

theorem mixed_signs_code028 : directData.mixedMaps[28]!.signs = mixedSigns028 :=
  map_signs_of_tuple _ 3 mixedNumbers028 mixedSigns028 mixed_map_data_code028

theorem mixed_dimension_code028 :
    ((mixedCoordinates directData).gram 28).dimension = 18 :=
  mixed_dimension_of_queries directData 28 3 18
    mixed_representative_code028 mixed_gram_dimension003

theorem mixed_shape_code028 :
    directData.mixedMaps[28]!.representative < 5 ∧
      directData.mixedMaps[28]!.signs.size = directData.mixedMaps[28]!.pairNumbers.size ∧
      directData.mixedMaps[28]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 28).dimension := by
  apply mixed_shape_of_queries directData 28 3 18
    mixed_representative_code028 (by decide)
  · rw [mixed_signs_code028]
    decide
  · rw [mixed_numbers_code028]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers029 : Array Nat := #[117, 306, 367, 431, 490, 611, 832, 1866, 1944]
def holoSigns029 : Array Int := #[1, 1, 1, 1, 1, 1, 1, (-1), (-1)]

theorem holo_map_data_code029 :
    (directData.holoMaps[29]!.representative,
      directData.holoMaps[29]!.pairNumbers,
      directData.holoMaps[29]!.signs) =
        (3,holoNumbers029,holoSigns029) := by
  exact projection_of_list_query directData.holoMaps 29
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers029,holoSigns029) (by decide +kernel)

theorem holo_representative_code029 : directData.holoMaps[29]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers029 holoSigns029 holo_map_data_code029

theorem holo_numbers_code029 : directData.holoMaps[29]!.pairNumbers = holoNumbers029 :=
  map_numbers_of_tuple _ 3 holoNumbers029 holoSigns029 holo_map_data_code029

theorem holo_signs_code029 : directData.holoMaps[29]!.signs = holoSigns029 :=
  map_signs_of_tuple _ 3 holoNumbers029 holoSigns029 holo_map_data_code029

theorem holo_dimension_code029 :
    ((holoCoordinates directData).gram 29).dimension = 9 :=
  holo_dimension_of_queries directData 29 3 9
    holo_representative_code029 holo_gram_dimension003

theorem holo_shape_code029 :
    directData.holoMaps[29]!.representative < 5 ∧
      directData.holoMaps[29]!.signs.size = directData.holoMaps[29]!.pairNumbers.size ∧
      directData.holoMaps[29]!.pairNumbers.size =
        ((holoCoordinates directData).gram 29).dimension := by
  apply holo_shape_of_queries directData 29 3 9
    holo_representative_code029 (by decide)
  · rw [holo_signs_code029]
    decide
  · rw [holo_numbers_code029]
    decide
  · exact holo_gram_dimension003

def mixedNumbers029 : Array Nat := #[118, 316, 382, 452, 518, 656, 923, 3154, 3220, 3290, 3356, 3418, 3497, 3560, 2607, 2805, 3927, 4125]
def mixedSigns029 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code029 :
    (directData.mixedMaps[29]!.representative,
      directData.mixedMaps[29]!.pairNumbers,
      directData.mixedMaps[29]!.signs) =
        (3,mixedNumbers029,mixedSigns029) := by
  exact projection_of_list_query directData.mixedMaps 29
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers029,mixedSigns029) (by decide +kernel)

theorem mixed_representative_code029 : directData.mixedMaps[29]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers029 mixedSigns029 mixed_map_data_code029

theorem mixed_numbers_code029 : directData.mixedMaps[29]!.pairNumbers = mixedNumbers029 :=
  map_numbers_of_tuple _ 3 mixedNumbers029 mixedSigns029 mixed_map_data_code029

theorem mixed_signs_code029 : directData.mixedMaps[29]!.signs = mixedSigns029 :=
  map_signs_of_tuple _ 3 mixedNumbers029 mixedSigns029 mixed_map_data_code029

theorem mixed_dimension_code029 :
    ((mixedCoordinates directData).gram 29).dimension = 18 :=
  mixed_dimension_of_queries directData 29 3 18
    mixed_representative_code029 mixed_gram_dimension003

theorem mixed_shape_code029 :
    directData.mixedMaps[29]!.representative < 5 ∧
      directData.mixedMaps[29]!.signs.size = directData.mixedMaps[29]!.pairNumbers.size ∧
      directData.mixedMaps[29]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 29).dimension := by
  apply mixed_shape_of_queries directData 29 3 18
    mixed_representative_code029 (by decide)
  · rw [mixed_signs_code029]
    decide
  · rw [mixed_numbers_code029]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers030 : Array Nat := #[384, 1047, 1188]
def holoSigns030 : Array Int := #[1, 1, 1]

theorem holo_map_data_code030 :
    (directData.holoMaps[30]!.representative,
      directData.holoMaps[30]!.pairNumbers,
      directData.holoMaps[30]!.signs) =
        (4,holoNumbers030,holoSigns030) := by
  exact projection_of_list_query directData.holoMaps 30
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers030,holoSigns030) (by decide +kernel)

theorem holo_representative_code030 : directData.holoMaps[30]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers030 holoSigns030 holo_map_data_code030

theorem holo_numbers_code030 : directData.holoMaps[30]!.pairNumbers = holoNumbers030 :=
  map_numbers_of_tuple _ 4 holoNumbers030 holoSigns030 holo_map_data_code030

theorem holo_signs_code030 : directData.holoMaps[30]!.signs = holoSigns030 :=
  map_signs_of_tuple _ 4 holoNumbers030 holoSigns030 holo_map_data_code030

theorem holo_dimension_code030 :
    ((holoCoordinates directData).gram 30).dimension = 3 :=
  holo_dimension_of_queries directData 30 4 3
    holo_representative_code030 holo_gram_dimension004

theorem holo_shape_code030 :
    directData.holoMaps[30]!.representative < 5 ∧
      directData.holoMaps[30]!.signs.size = directData.holoMaps[30]!.pairNumbers.size ∧
      directData.holoMaps[30]!.pairNumbers.size =
        ((holoCoordinates directData).gram 30).dimension := by
  apply holo_shape_of_queries directData 30 4 3
    holo_representative_code030 (by decide)
  · rw [holo_signs_code030]
    decide
  · rw [holo_numbers_code030]
    decide
  · exact holo_gram_dimension004

def mixedNumbers030 : Array Nat := #[399, 1200, 1398, 3906, 4104, 4293]
def mixedSigns030 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code030 :
    (directData.mixedMaps[30]!.representative,
      directData.mixedMaps[30]!.pairNumbers,
      directData.mixedMaps[30]!.signs) =
        (4,mixedNumbers030,mixedSigns030) := by
  exact projection_of_list_query directData.mixedMaps 30
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers030,mixedSigns030) (by decide +kernel)

theorem mixed_representative_code030 : directData.mixedMaps[30]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers030 mixedSigns030 mixed_map_data_code030

theorem mixed_numbers_code030 : directData.mixedMaps[30]!.pairNumbers = mixedNumbers030 :=
  map_numbers_of_tuple _ 4 mixedNumbers030 mixedSigns030 mixed_map_data_code030

theorem mixed_signs_code030 : directData.mixedMaps[30]!.signs = mixedSigns030 :=
  map_signs_of_tuple _ 4 mixedNumbers030 mixedSigns030 mixed_map_data_code030

theorem mixed_dimension_code030 :
    ((mixedCoordinates directData).gram 30).dimension = 6 :=
  mixed_dimension_of_queries directData 30 4 6
    mixed_representative_code030 mixed_gram_dimension004

theorem mixed_shape_code030 :
    directData.mixedMaps[30]!.representative < 5 ∧
      directData.mixedMaps[30]!.signs.size = directData.mixedMaps[30]!.pairNumbers.size ∧
      directData.mixedMaps[30]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 30).dimension := by
  apply mixed_shape_of_queries directData 30 4 6
    mixed_representative_code030 (by decide)
  · rw [mixed_signs_code030]
    decide
  · rw [mixed_numbers_code030]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers031 : Array Nat := #[374, 1037, 1178]
def holoSigns031 : Array Int := #[1, 1, 1]

theorem holo_map_data_code031 :
    (directData.holoMaps[31]!.representative,
      directData.holoMaps[31]!.pairNumbers,
      directData.holoMaps[31]!.signs) =
        (4,holoNumbers031,holoSigns031) := by
  exact projection_of_list_query directData.holoMaps 31
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers031,holoSigns031) (by decide +kernel)

theorem holo_representative_code031 : directData.holoMaps[31]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers031 holoSigns031 holo_map_data_code031

theorem holo_numbers_code031 : directData.holoMaps[31]!.pairNumbers = holoNumbers031 :=
  map_numbers_of_tuple _ 4 holoNumbers031 holoSigns031 holo_map_data_code031

theorem holo_signs_code031 : directData.holoMaps[31]!.signs = holoSigns031 :=
  map_signs_of_tuple _ 4 holoNumbers031 holoSigns031 holo_map_data_code031

theorem holo_dimension_code031 :
    ((holoCoordinates directData).gram 31).dimension = 3 :=
  holo_dimension_of_queries directData 31 4 3
    holo_representative_code031 holo_gram_dimension004

theorem holo_shape_code031 :
    directData.holoMaps[31]!.representative < 5 ∧
      directData.holoMaps[31]!.signs.size = directData.holoMaps[31]!.pairNumbers.size ∧
      directData.holoMaps[31]!.pairNumbers.size =
        ((holoCoordinates directData).gram 31).dimension := by
  apply holo_shape_of_queries directData 31 4 3
    holo_representative_code031 (by decide)
  · rw [holo_signs_code031]
    decide
  · rw [holo_numbers_code031]
    decide
  · exact holo_gram_dimension004

def mixedNumbers031 : Array Nat := #[389, 1190, 1388, 3236, 3434, 3623]
def mixedSigns031 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code031 :
    (directData.mixedMaps[31]!.representative,
      directData.mixedMaps[31]!.pairNumbers,
      directData.mixedMaps[31]!.signs) =
        (4,mixedNumbers031,mixedSigns031) := by
  exact projection_of_list_query directData.mixedMaps 31
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers031,mixedSigns031) (by decide +kernel)

theorem mixed_representative_code031 : directData.mixedMaps[31]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers031 mixedSigns031 mixed_map_data_code031

theorem mixed_numbers_code031 : directData.mixedMaps[31]!.pairNumbers = mixedNumbers031 :=
  map_numbers_of_tuple _ 4 mixedNumbers031 mixedSigns031 mixed_map_data_code031

theorem mixed_signs_code031 : directData.mixedMaps[31]!.signs = mixedSigns031 :=
  map_signs_of_tuple _ 4 mixedNumbers031 mixedSigns031 mixed_map_data_code031

theorem mixed_dimension_code031 :
    ((mixedCoordinates directData).gram 31).dimension = 6 :=
  mixed_dimension_of_queries directData 31 4 6
    mixed_representative_code031 mixed_gram_dimension004

theorem mixed_shape_code031 :
    directData.mixedMaps[31]!.representative < 5 ∧
      directData.mixedMaps[31]!.signs.size = directData.mixedMaps[31]!.pairNumbers.size ∧
      directData.mixedMaps[31]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 31).dimension := by
  apply mixed_shape_of_queries directData 31 4 6
    mixed_representative_code031 (by decide)
  · rw [mixed_signs_code031]
    decide
  · rw [mixed_numbers_code031]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data
