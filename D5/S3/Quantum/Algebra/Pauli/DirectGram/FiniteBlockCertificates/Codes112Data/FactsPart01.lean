/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/FactsPart01
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/FactsPart01.holo_map_data_code123
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers123 : Array Nat := #[835, 1361, 1556]
def holoSigns123 : Array Int := #[1, 1, 1]

theorem holo_map_data_code123 :
    (directData.holoMaps[123]!.representative,
      directData.holoMaps[123]!.pairNumbers,
      directData.holoMaps[123]!.signs) =
        (4,holoNumbers123,holoSigns123) := by
  exact projection_of_list_query directData.holoMaps 123
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers123,holoSigns123) (by decide +kernel)

theorem holo_representative_code123 : directData.holoMaps[123]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers123 holoSigns123 holo_map_data_code123

theorem holo_numbers_code123 : directData.holoMaps[123]!.pairNumbers = holoNumbers123 :=
  map_numbers_of_tuple _ 4 holoNumbers123 holoSigns123 holo_map_data_code123

theorem holo_signs_code123 : directData.holoMaps[123]!.signs = holoSigns123 :=
  map_signs_of_tuple _ 4 holoNumbers123 holoSigns123 holo_map_data_code123

theorem holo_dimension_code123 :
    ((holoCoordinates directData).gram 123).dimension = 3 :=
  holo_dimension_of_queries directData 123 4 3
    holo_representative_code123 holo_gram_dimension004

theorem holo_shape_code123 :
    directData.holoMaps[123]!.representative < 5 ∧
      directData.holoMaps[123]!.signs.size = directData.holoMaps[123]!.pairNumbers.size ∧
      directData.holoMaps[123]!.pairNumbers.size =
        ((holoCoordinates directData).gram 123).dimension := by
  apply holo_shape_of_queries directData 123 4 3
    holo_representative_code123 (by decide)
  · rw [holo_signs_code123]
    decide
  · rw [holo_numbers_code123]
    decide
  · exact holo_gram_dimension004

def mixedNumbers123 : Array Nat := #[926, 1661, 1991, 3245, 3575, 3698]
def mixedSigns123 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code123 :
    (directData.mixedMaps[123]!.representative,
      directData.mixedMaps[123]!.pairNumbers,
      directData.mixedMaps[123]!.signs) =
        (4,mixedNumbers123,mixedSigns123) := by
  exact projection_of_list_query directData.mixedMaps 123
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers123,mixedSigns123) (by decide +kernel)

theorem mixed_representative_code123 : directData.mixedMaps[123]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers123 mixedSigns123 mixed_map_data_code123

theorem mixed_numbers_code123 : directData.mixedMaps[123]!.pairNumbers = mixedNumbers123 :=
  map_numbers_of_tuple _ 4 mixedNumbers123 mixedSigns123 mixed_map_data_code123

theorem mixed_signs_code123 : directData.mixedMaps[123]!.signs = mixedSigns123 :=
  map_signs_of_tuple _ 4 mixedNumbers123 mixedSigns123 mixed_map_data_code123

theorem mixed_dimension_code123 :
    ((mixedCoordinates directData).gram 123).dimension = 6 :=
  mixed_dimension_of_queries directData 123 4 6
    mixed_representative_code123 mixed_gram_dimension004

theorem mixed_shape_code123 :
    directData.mixedMaps[123]!.representative < 5 ∧
      directData.mixedMaps[123]!.signs.size = directData.mixedMaps[123]!.pairNumbers.size ∧
      directData.mixedMaps[123]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 123).dimension := by
  apply mixed_shape_of_queries directData 123 4 6
    mixed_representative_code123 (by decide)
  · rw [mixed_signs_code123]
    decide
  · rw [mixed_numbers_code123]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers124 : Array Nat := #[624, 1643, 1773]
def holoSigns124 : Array Int := #[1, 1, 1]

theorem holo_map_data_code124 :
    (directData.holoMaps[124]!.representative,
      directData.holoMaps[124]!.pairNumbers,
      directData.holoMaps[124]!.signs) =
        (4,holoNumbers124,holoSigns124) := by
  exact projection_of_list_query directData.holoMaps 124
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers124,holoSigns124) (by decide +kernel)

theorem holo_representative_code124 : directData.holoMaps[124]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers124 holoSigns124 holo_map_data_code124

theorem holo_numbers_code124 : directData.holoMaps[124]!.pairNumbers = holoNumbers124 :=
  map_numbers_of_tuple _ 4 holoNumbers124 holoSigns124 holo_map_data_code124

theorem holo_signs_code124 : directData.holoMaps[124]!.signs = holoSigns124 :=
  map_signs_of_tuple _ 4 holoNumbers124 holoSigns124 holo_map_data_code124

theorem holo_dimension_code124 :
    ((holoCoordinates directData).gram 124).dimension = 3 :=
  holo_dimension_of_queries directData 124 4 3
    holo_representative_code124 holo_gram_dimension004

theorem holo_shape_code124 :
    directData.holoMaps[124]!.representative < 5 ∧
      directData.holoMaps[124]!.signs.size = directData.holoMaps[124]!.pairNumbers.size ∧
      directData.holoMaps[124]!.pairNumbers.size =
        ((holoCoordinates directData).gram 124).dimension := by
  apply holo_shape_of_queries directData 124 4 3
    holo_representative_code124 (by decide)
  · rw [holo_signs_code124]
    decide
  · rw [holo_numbers_code124]
    decide
  · exact holo_gram_dimension004

def mixedNumbers124 : Array Nat := #[669, 2139, 2403, 3921, 4185, 4431]
def mixedSigns124 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code124 :
    (directData.mixedMaps[124]!.representative,
      directData.mixedMaps[124]!.pairNumbers,
      directData.mixedMaps[124]!.signs) =
        (4,mixedNumbers124,mixedSigns124) := by
  exact projection_of_list_query directData.mixedMaps 124
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers124,mixedSigns124) (by decide +kernel)

theorem mixed_representative_code124 : directData.mixedMaps[124]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers124 mixedSigns124 mixed_map_data_code124

theorem mixed_numbers_code124 : directData.mixedMaps[124]!.pairNumbers = mixedNumbers124 :=
  map_numbers_of_tuple _ 4 mixedNumbers124 mixedSigns124 mixed_map_data_code124

theorem mixed_signs_code124 : directData.mixedMaps[124]!.signs = mixedSigns124 :=
  map_signs_of_tuple _ 4 mixedNumbers124 mixedSigns124 mixed_map_data_code124

theorem mixed_dimension_code124 :
    ((mixedCoordinates directData).gram 124).dimension = 6 :=
  mixed_dimension_of_queries directData 124 4 6
    mixed_representative_code124 mixed_gram_dimension004

theorem mixed_shape_code124 :
    directData.mixedMaps[124]!.representative < 5 ∧
      directData.mixedMaps[124]!.signs.size = directData.mixedMaps[124]!.pairNumbers.size ∧
      directData.mixedMaps[124]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 124).dimension := by
  apply mixed_shape_of_queries directData 124 4 6
    mixed_representative_code124 (by decide)
  · rw [mixed_signs_code124]
    decide
  · rw [mixed_numbers_code124]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers125 : Array Nat := #[614, 1633, 1763]
def holoSigns125 : Array Int := #[1, 1, 1]

theorem holo_map_data_code125 :
    (directData.holoMaps[125]!.representative,
      directData.holoMaps[125]!.pairNumbers,
      directData.holoMaps[125]!.signs) =
        (4,holoNumbers125,holoSigns125) := by
  exact projection_of_list_query directData.holoMaps 125
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers125,holoSigns125) (by decide +kernel)

theorem holo_representative_code125 : directData.holoMaps[125]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers125 holoSigns125 holo_map_data_code125

theorem holo_numbers_code125 : directData.holoMaps[125]!.pairNumbers = holoNumbers125 :=
  map_numbers_of_tuple _ 4 holoNumbers125 holoSigns125 holo_map_data_code125

theorem holo_signs_code125 : directData.holoMaps[125]!.signs = holoSigns125 :=
  map_signs_of_tuple _ 4 holoNumbers125 holoSigns125 holo_map_data_code125

theorem holo_dimension_code125 :
    ((holoCoordinates directData).gram 125).dimension = 3 :=
  holo_dimension_of_queries directData 125 4 3
    holo_representative_code125 holo_gram_dimension004

theorem holo_shape_code125 :
    directData.holoMaps[125]!.representative < 5 ∧
      directData.holoMaps[125]!.signs.size = directData.holoMaps[125]!.pairNumbers.size ∧
      directData.holoMaps[125]!.pairNumbers.size =
        ((holoCoordinates directData).gram 125).dimension := by
  apply holo_shape_of_queries directData 125 4 3
    holo_representative_code125 (by decide)
  · rw [holo_signs_code125]
    decide
  · rw [holo_numbers_code125]
    decide
  · exact holo_gram_dimension004

def mixedNumbers125 : Array Nat := #[659, 2129, 2393, 3251, 3515, 3761]
def mixedSigns125 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code125 :
    (directData.mixedMaps[125]!.representative,
      directData.mixedMaps[125]!.pairNumbers,
      directData.mixedMaps[125]!.signs) =
        (4,mixedNumbers125,mixedSigns125) := by
  exact projection_of_list_query directData.mixedMaps 125
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers125,mixedSigns125) (by decide +kernel)

theorem mixed_representative_code125 : directData.mixedMaps[125]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers125 mixedSigns125 mixed_map_data_code125

theorem mixed_numbers_code125 : directData.mixedMaps[125]!.pairNumbers = mixedNumbers125 :=
  map_numbers_of_tuple _ 4 mixedNumbers125 mixedSigns125 mixed_map_data_code125

theorem mixed_signs_code125 : directData.mixedMaps[125]!.signs = mixedSigns125 :=
  map_signs_of_tuple _ 4 mixedNumbers125 mixedSigns125 mixed_map_data_code125

theorem mixed_dimension_code125 :
    ((mixedCoordinates directData).gram 125).dimension = 6 :=
  mixed_dimension_of_queries directData 125 4 6
    mixed_representative_code125 mixed_gram_dimension004

theorem mixed_shape_code125 :
    directData.mixedMaps[125]!.representative < 5 ∧
      directData.mixedMaps[125]!.signs.size = directData.mixedMaps[125]!.pairNumbers.size ∧
      directData.mixedMaps[125]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 125).dimension := by
  apply mixed_shape_of_queries directData 125 4 6
    mixed_representative_code125 (by decide)
  · rw [mixed_signs_code125]
    decide
  · rw [mixed_numbers_code125]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers126 : Array Nat := #[623, 1370, 1528]
def holoSigns126 : Array Int := #[1, 1, 1]

theorem holo_map_data_code126 :
    (directData.holoMaps[126]!.representative,
      directData.holoMaps[126]!.pairNumbers,
      directData.holoMaps[126]!.signs) =
        (4,holoNumbers126,holoSigns126) := by
  exact projection_of_list_query directData.holoMaps 126
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers126,holoSigns126) (by decide +kernel)

theorem holo_representative_code126 : directData.holoMaps[126]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers126 holoSigns126 holo_map_data_code126

theorem holo_numbers_code126 : directData.holoMaps[126]!.pairNumbers = holoNumbers126 :=
  map_numbers_of_tuple _ 4 holoNumbers126 holoSigns126 holo_map_data_code126

theorem holo_signs_code126 : directData.holoMaps[126]!.signs = holoSigns126 :=
  map_signs_of_tuple _ 4 holoNumbers126 holoSigns126 holo_map_data_code126

theorem holo_dimension_code126 :
    ((holoCoordinates directData).gram 126).dimension = 3 :=
  holo_dimension_of_queries directData 126 4 3
    holo_representative_code126 holo_gram_dimension004

theorem holo_shape_code126 :
    directData.holoMaps[126]!.representative < 5 ∧
      directData.holoMaps[126]!.signs.size = directData.holoMaps[126]!.pairNumbers.size ∧
      directData.holoMaps[126]!.pairNumbers.size =
        ((holoCoordinates directData).gram 126).dimension := by
  apply holo_shape_of_queries directData 126 4 3
    holo_representative_code126 (by decide)
  · rw [holo_signs_code126]
    decide
  · rw [holo_numbers_code126]
    decide
  · exact holo_gram_dimension004

def mixedNumbers126 : Array Nat := #[668, 1670, 1934, 3914, 4178, 4364]
def mixedSigns126 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code126 :
    (directData.mixedMaps[126]!.representative,
      directData.mixedMaps[126]!.pairNumbers,
      directData.mixedMaps[126]!.signs) =
        (4,mixedNumbers126,mixedSigns126) := by
  exact projection_of_list_query directData.mixedMaps 126
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers126,mixedSigns126) (by decide +kernel)

theorem mixed_representative_code126 : directData.mixedMaps[126]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers126 mixedSigns126 mixed_map_data_code126

theorem mixed_numbers_code126 : directData.mixedMaps[126]!.pairNumbers = mixedNumbers126 :=
  map_numbers_of_tuple _ 4 mixedNumbers126 mixedSigns126 mixed_map_data_code126

theorem mixed_signs_code126 : directData.mixedMaps[126]!.signs = mixedSigns126 :=
  map_signs_of_tuple _ 4 mixedNumbers126 mixedSigns126 mixed_map_data_code126

theorem mixed_dimension_code126 :
    ((mixedCoordinates directData).gram 126).dimension = 6 :=
  mixed_dimension_of_queries directData 126 4 6
    mixed_representative_code126 mixed_gram_dimension004

theorem mixed_shape_code126 :
    directData.mixedMaps[126]!.representative < 5 ∧
      directData.mixedMaps[126]!.signs.size = directData.mixedMaps[126]!.pairNumbers.size ∧
      directData.mixedMaps[126]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 126).dimension := by
  apply mixed_shape_of_queries directData 126 4 6
    mixed_representative_code126 (by decide)
  · rw [mixed_signs_code126]
    decide
  · rw [mixed_numbers_code126]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers127 : Array Nat := #[613, 1360, 1518]
def holoSigns127 : Array Int := #[1, 1, 1]

theorem holo_map_data_code127 :
    (directData.holoMaps[127]!.representative,
      directData.holoMaps[127]!.pairNumbers,
      directData.holoMaps[127]!.signs) =
        (4,holoNumbers127,holoSigns127) := by
  exact projection_of_list_query directData.holoMaps 127
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers127,holoSigns127) (by decide +kernel)

theorem holo_representative_code127 : directData.holoMaps[127]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers127 holoSigns127 holo_map_data_code127

theorem holo_numbers_code127 : directData.holoMaps[127]!.pairNumbers = holoNumbers127 :=
  map_numbers_of_tuple _ 4 holoNumbers127 holoSigns127 holo_map_data_code127

theorem holo_signs_code127 : directData.holoMaps[127]!.signs = holoSigns127 :=
  map_signs_of_tuple _ 4 holoNumbers127 holoSigns127 holo_map_data_code127

theorem holo_dimension_code127 :
    ((holoCoordinates directData).gram 127).dimension = 3 :=
  holo_dimension_of_queries directData 127 4 3
    holo_representative_code127 holo_gram_dimension004

theorem holo_shape_code127 :
    directData.holoMaps[127]!.representative < 5 ∧
      directData.holoMaps[127]!.signs.size = directData.holoMaps[127]!.pairNumbers.size ∧
      directData.holoMaps[127]!.pairNumbers.size =
        ((holoCoordinates directData).gram 127).dimension := by
  apply holo_shape_of_queries directData 127 4 3
    holo_representative_code127 (by decide)
  · rw [holo_signs_code127]
    decide
  · rw [holo_numbers_code127]
    decide
  · exact holo_gram_dimension004

def mixedNumbers127 : Array Nat := #[658, 1660, 1924, 3244, 3508, 3694]
def mixedSigns127 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code127 :
    (directData.mixedMaps[127]!.representative,
      directData.mixedMaps[127]!.pairNumbers,
      directData.mixedMaps[127]!.signs) =
        (4,mixedNumbers127,mixedSigns127) := by
  exact projection_of_list_query directData.mixedMaps 127
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers127,mixedSigns127) (by decide +kernel)

theorem mixed_representative_code127 : directData.mixedMaps[127]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers127 mixedSigns127 mixed_map_data_code127

theorem mixed_numbers_code127 : directData.mixedMaps[127]!.pairNumbers = mixedNumbers127 :=
  map_numbers_of_tuple _ 4 mixedNumbers127 mixedSigns127 mixed_map_data_code127

theorem mixed_signs_code127 : directData.mixedMaps[127]!.signs = mixedSigns127 :=
  map_signs_of_tuple _ 4 mixedNumbers127 mixedSigns127 mixed_map_data_code127

theorem mixed_dimension_code127 :
    ((mixedCoordinates directData).gram 127).dimension = 6 :=
  mixed_dimension_of_queries directData 127 4 6
    mixed_representative_code127 mixed_gram_dimension004

theorem mixed_shape_code127 :
    directData.mixedMaps[127]!.representative < 5 ∧
      directData.mixedMaps[127]!.signs.size = directData.mixedMaps[127]!.pairNumbers.size ∧
      directData.mixedMaps[127]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 127).dimension := by
  apply mixed_shape_of_queries directData 127 4 6
    mixed_representative_code127 (by decide)
  · rw [mixed_signs_code127]
    decide
  · rw [mixed_numbers_code127]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data
