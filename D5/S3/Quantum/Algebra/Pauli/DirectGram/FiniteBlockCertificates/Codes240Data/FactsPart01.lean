/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/FactsPart01
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/FactsPart01.holo_map_data_code251
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers251 : Array Nat := #[888, 1403, 1557]
def holoSigns251 : Array Int := #[1, 1, 1]

theorem holo_map_data_code251 :
    (directData.holoMaps[251]!.representative,
      directData.holoMaps[251]!.pairNumbers,
      directData.holoMaps[251]!.signs) =
        (4,holoNumbers251,holoSigns251) := by
  exact projection_of_list_query directData.holoMaps 251
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers251,holoSigns251) (by decide +kernel)

theorem holo_representative_code251 : directData.holoMaps[251]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers251 holoSigns251 holo_map_data_code251

theorem holo_numbers_code251 : directData.holoMaps[251]!.pairNumbers = holoNumbers251 :=
  map_numbers_of_tuple _ 4 holoNumbers251 holoSigns251 holo_map_data_code251

theorem holo_signs_code251 : directData.holoMaps[251]!.signs = holoSigns251 :=
  map_signs_of_tuple _ 4 holoNumbers251 holoSigns251 holo_map_data_code251

theorem holo_dimension_code251 :
    ((holoCoordinates directData).gram 251).dimension = 3 :=
  holo_dimension_of_queries directData 251 4 3
    holo_representative_code251 holo_gram_dimension004

theorem holo_shape_code251 :
    directData.holoMaps[251]!.representative < 5 ∧
      directData.holoMaps[251]!.signs.size = directData.holoMaps[251]!.pairNumbers.size ∧
      directData.holoMaps[251]!.pairNumbers.size =
        ((holoCoordinates directData).gram 251).dimension := by
  apply holo_shape_of_queries directData 251 4 3
    holo_representative_code251 (by decide)
  · rw [holo_signs_code251]
    decide
  · rw [holo_numbers_code251]
    decide
  · exact holo_gram_dimension004

def mixedNumbers251 : Array Nat := #[993, 1728, 1992, 3312, 3576, 3699]
def mixedSigns251 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code251 :
    (directData.mixedMaps[251]!.representative,
      directData.mixedMaps[251]!.pairNumbers,
      directData.mixedMaps[251]!.signs) =
        (4,mixedNumbers251,mixedSigns251) := by
  exact projection_of_list_query directData.mixedMaps 251
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers251,mixedSigns251) (by decide +kernel)

theorem mixed_representative_code251 : directData.mixedMaps[251]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers251 mixedSigns251 mixed_map_data_code251

theorem mixed_numbers_code251 : directData.mixedMaps[251]!.pairNumbers = mixedNumbers251 :=
  map_numbers_of_tuple _ 4 mixedNumbers251 mixedSigns251 mixed_map_data_code251

theorem mixed_signs_code251 : directData.mixedMaps[251]!.signs = mixedSigns251 :=
  map_signs_of_tuple _ 4 mixedNumbers251 mixedSigns251 mixed_map_data_code251

theorem mixed_dimension_code251 :
    ((mixedCoordinates directData).gram 251).dimension = 6 :=
  mixed_dimension_of_queries directData 251 4 6
    mixed_representative_code251 mixed_gram_dimension004

theorem mixed_shape_code251 :
    directData.mixedMaps[251]!.representative < 5 ∧
      directData.mixedMaps[251]!.signs.size = directData.mixedMaps[251]!.pairNumbers.size ∧
      directData.mixedMaps[251]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 251).dimension := by
  apply mixed_shape_of_queries directData 251 4 6
    mixed_representative_code251 (by decide)
  · rw [mixed_signs_code251]
    decide
  · rw [mixed_numbers_code251]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers252 : Array Nat := #[681, 1678, 1774]
def holoSigns252 : Array Int := #[1, 1, 1]

theorem holo_map_data_code252 :
    (directData.holoMaps[252]!.representative,
      directData.holoMaps[252]!.pairNumbers,
      directData.holoMaps[252]!.signs) =
        (4,holoNumbers252,holoSigns252) := by
  exact projection_of_list_query directData.holoMaps 252
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers252,holoSigns252) (by decide +kernel)

theorem holo_representative_code252 : directData.holoMaps[252]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers252 holoSigns252 holo_map_data_code252

theorem holo_numbers_code252 : directData.holoMaps[252]!.pairNumbers = holoNumbers252 :=
  map_numbers_of_tuple _ 4 holoNumbers252 holoSigns252 holo_map_data_code252

theorem holo_signs_code252 : directData.holoMaps[252]!.signs = holoSigns252 :=
  map_signs_of_tuple _ 4 holoNumbers252 holoSigns252 holo_map_data_code252

theorem holo_dimension_code252 :
    ((holoCoordinates directData).gram 252).dimension = 3 :=
  holo_dimension_of_queries directData 252 4 3
    holo_representative_code252 holo_gram_dimension004

theorem holo_shape_code252 :
    directData.holoMaps[252]!.representative < 5 ∧
      directData.holoMaps[252]!.signs.size = directData.holoMaps[252]!.pairNumbers.size ∧
      directData.holoMaps[252]!.pairNumbers.size =
        ((holoCoordinates directData).gram 252).dimension := by
  apply holo_shape_of_queries directData 252 4 3
    holo_representative_code252 (by decide)
  · rw [holo_signs_code252]
    decide
  · rw [holo_numbers_code252]
    decide
  · exact holo_gram_dimension004

def mixedNumbers252 : Array Nat := #[736, 2206, 2404, 3988, 4186, 4432]
def mixedSigns252 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code252 :
    (directData.mixedMaps[252]!.representative,
      directData.mixedMaps[252]!.pairNumbers,
      directData.mixedMaps[252]!.signs) =
        (4,mixedNumbers252,mixedSigns252) := by
  exact projection_of_list_query directData.mixedMaps 252
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers252,mixedSigns252) (by decide +kernel)

theorem mixed_representative_code252 : directData.mixedMaps[252]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers252 mixedSigns252 mixed_map_data_code252

theorem mixed_numbers_code252 : directData.mixedMaps[252]!.pairNumbers = mixedNumbers252 :=
  map_numbers_of_tuple _ 4 mixedNumbers252 mixedSigns252 mixed_map_data_code252

theorem mixed_signs_code252 : directData.mixedMaps[252]!.signs = mixedSigns252 :=
  map_signs_of_tuple _ 4 mixedNumbers252 mixedSigns252 mixed_map_data_code252

theorem mixed_dimension_code252 :
    ((mixedCoordinates directData).gram 252).dimension = 6 :=
  mixed_dimension_of_queries directData 252 4 6
    mixed_representative_code252 mixed_gram_dimension004

theorem mixed_shape_code252 :
    directData.mixedMaps[252]!.representative < 5 ∧
      directData.mixedMaps[252]!.signs.size = directData.mixedMaps[252]!.pairNumbers.size ∧
      directData.mixedMaps[252]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 252).dimension := by
  apply mixed_shape_of_queries directData 252 4 6
    mixed_representative_code252 (by decide)
  · rw [mixed_signs_code252]
    decide
  · rw [mixed_numbers_code252]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers253 : Array Nat := #[671, 1668, 1764]
def holoSigns253 : Array Int := #[1, 1, 1]

theorem holo_map_data_code253 :
    (directData.holoMaps[253]!.representative,
      directData.holoMaps[253]!.pairNumbers,
      directData.holoMaps[253]!.signs) =
        (4,holoNumbers253,holoSigns253) := by
  exact projection_of_list_query directData.holoMaps 253
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers253,holoSigns253) (by decide +kernel)

theorem holo_representative_code253 : directData.holoMaps[253]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers253 holoSigns253 holo_map_data_code253

theorem holo_numbers_code253 : directData.holoMaps[253]!.pairNumbers = holoNumbers253 :=
  map_numbers_of_tuple _ 4 holoNumbers253 holoSigns253 holo_map_data_code253

theorem holo_signs_code253 : directData.holoMaps[253]!.signs = holoSigns253 :=
  map_signs_of_tuple _ 4 holoNumbers253 holoSigns253 holo_map_data_code253

theorem holo_dimension_code253 :
    ((holoCoordinates directData).gram 253).dimension = 3 :=
  holo_dimension_of_queries directData 253 4 3
    holo_representative_code253 holo_gram_dimension004

theorem holo_shape_code253 :
    directData.holoMaps[253]!.representative < 5 ∧
      directData.holoMaps[253]!.signs.size = directData.holoMaps[253]!.pairNumbers.size ∧
      directData.holoMaps[253]!.pairNumbers.size =
        ((holoCoordinates directData).gram 253).dimension := by
  apply holo_shape_of_queries directData 253 4 3
    holo_representative_code253 (by decide)
  · rw [holo_signs_code253]
    decide
  · rw [holo_numbers_code253]
    decide
  · exact holo_gram_dimension004

def mixedNumbers253 : Array Nat := #[726, 2196, 2394, 3318, 3516, 3762]
def mixedSigns253 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code253 :
    (directData.mixedMaps[253]!.representative,
      directData.mixedMaps[253]!.pairNumbers,
      directData.mixedMaps[253]!.signs) =
        (4,mixedNumbers253,mixedSigns253) := by
  exact projection_of_list_query directData.mixedMaps 253
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers253,mixedSigns253) (by decide +kernel)

theorem mixed_representative_code253 : directData.mixedMaps[253]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers253 mixedSigns253 mixed_map_data_code253

theorem mixed_numbers_code253 : directData.mixedMaps[253]!.pairNumbers = mixedNumbers253 :=
  map_numbers_of_tuple _ 4 mixedNumbers253 mixedSigns253 mixed_map_data_code253

theorem mixed_signs_code253 : directData.mixedMaps[253]!.signs = mixedSigns253 :=
  map_signs_of_tuple _ 4 mixedNumbers253 mixedSigns253 mixed_map_data_code253

theorem mixed_dimension_code253 :
    ((mixedCoordinates directData).gram 253).dimension = 6 :=
  mixed_dimension_of_queries directData 253 4 6
    mixed_representative_code253 mixed_gram_dimension004

theorem mixed_shape_code253 :
    directData.mixedMaps[253]!.representative < 5 ∧
      directData.mixedMaps[253]!.signs.size = directData.mixedMaps[253]!.pairNumbers.size ∧
      directData.mixedMaps[253]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 253).dimension := by
  apply mixed_shape_of_queries directData 253 4 6
    mixed_representative_code253 (by decide)
  · rw [mixed_signs_code253]
    decide
  · rw [mixed_numbers_code253]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers254 : Array Nat := #[680, 1412, 1529]
def holoSigns254 : Array Int := #[1, 1, 1]

theorem holo_map_data_code254 :
    (directData.holoMaps[254]!.representative,
      directData.holoMaps[254]!.pairNumbers,
      directData.holoMaps[254]!.signs) =
        (4,holoNumbers254,holoSigns254) := by
  exact projection_of_list_query directData.holoMaps 254
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers254,holoSigns254) (by decide +kernel)

theorem holo_representative_code254 : directData.holoMaps[254]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers254 holoSigns254 holo_map_data_code254

theorem holo_numbers_code254 : directData.holoMaps[254]!.pairNumbers = holoNumbers254 :=
  map_numbers_of_tuple _ 4 holoNumbers254 holoSigns254 holo_map_data_code254

theorem holo_signs_code254 : directData.holoMaps[254]!.signs = holoSigns254 :=
  map_signs_of_tuple _ 4 holoNumbers254 holoSigns254 holo_map_data_code254

theorem holo_dimension_code254 :
    ((holoCoordinates directData).gram 254).dimension = 3 :=
  holo_dimension_of_queries directData 254 4 3
    holo_representative_code254 holo_gram_dimension004

theorem holo_shape_code254 :
    directData.holoMaps[254]!.representative < 5 ∧
      directData.holoMaps[254]!.signs.size = directData.holoMaps[254]!.pairNumbers.size ∧
      directData.holoMaps[254]!.pairNumbers.size =
        ((holoCoordinates directData).gram 254).dimension := by
  apply holo_shape_of_queries directData 254 4 3
    holo_representative_code254 (by decide)
  · rw [holo_signs_code254]
    decide
  · rw [holo_numbers_code254]
    decide
  · exact holo_gram_dimension004

def mixedNumbers254 : Array Nat := #[735, 1737, 1935, 3981, 4179, 4365]
def mixedSigns254 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code254 :
    (directData.mixedMaps[254]!.representative,
      directData.mixedMaps[254]!.pairNumbers,
      directData.mixedMaps[254]!.signs) =
        (4,mixedNumbers254,mixedSigns254) := by
  exact projection_of_list_query directData.mixedMaps 254
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers254,mixedSigns254) (by decide +kernel)

theorem mixed_representative_code254 : directData.mixedMaps[254]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers254 mixedSigns254 mixed_map_data_code254

theorem mixed_numbers_code254 : directData.mixedMaps[254]!.pairNumbers = mixedNumbers254 :=
  map_numbers_of_tuple _ 4 mixedNumbers254 mixedSigns254 mixed_map_data_code254

theorem mixed_signs_code254 : directData.mixedMaps[254]!.signs = mixedSigns254 :=
  map_signs_of_tuple _ 4 mixedNumbers254 mixedSigns254 mixed_map_data_code254

theorem mixed_dimension_code254 :
    ((mixedCoordinates directData).gram 254).dimension = 6 :=
  mixed_dimension_of_queries directData 254 4 6
    mixed_representative_code254 mixed_gram_dimension004

theorem mixed_shape_code254 :
    directData.mixedMaps[254]!.representative < 5 ∧
      directData.mixedMaps[254]!.signs.size = directData.mixedMaps[254]!.pairNumbers.size ∧
      directData.mixedMaps[254]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 254).dimension := by
  apply mixed_shape_of_queries directData 254 4 6
    mixed_representative_code254 (by decide)
  · rw [mixed_signs_code254]
    decide
  · rw [mixed_numbers_code254]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers255 : Array Nat := #[670, 1402, 1519]
def holoSigns255 : Array Int := #[1, 1, 1]

theorem holo_map_data_code255 :
    (directData.holoMaps[255]!.representative,
      directData.holoMaps[255]!.pairNumbers,
      directData.holoMaps[255]!.signs) =
        (4,holoNumbers255,holoSigns255) := by
  exact projection_of_list_query directData.holoMaps 255
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers255,holoSigns255) (by decide +kernel)

theorem holo_representative_code255 : directData.holoMaps[255]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers255 holoSigns255 holo_map_data_code255

theorem holo_numbers_code255 : directData.holoMaps[255]!.pairNumbers = holoNumbers255 :=
  map_numbers_of_tuple _ 4 holoNumbers255 holoSigns255 holo_map_data_code255

theorem holo_signs_code255 : directData.holoMaps[255]!.signs = holoSigns255 :=
  map_signs_of_tuple _ 4 holoNumbers255 holoSigns255 holo_map_data_code255

theorem holo_dimension_code255 :
    ((holoCoordinates directData).gram 255).dimension = 3 :=
  holo_dimension_of_queries directData 255 4 3
    holo_representative_code255 holo_gram_dimension004

theorem holo_shape_code255 :
    directData.holoMaps[255]!.representative < 5 ∧
      directData.holoMaps[255]!.signs.size = directData.holoMaps[255]!.pairNumbers.size ∧
      directData.holoMaps[255]!.pairNumbers.size =
        ((holoCoordinates directData).gram 255).dimension := by
  apply holo_shape_of_queries directData 255 4 3
    holo_representative_code255 (by decide)
  · rw [holo_signs_code255]
    decide
  · rw [holo_numbers_code255]
    decide
  · exact holo_gram_dimension004

def mixedNumbers255 : Array Nat := #[725, 1727, 1925, 3311, 3509, 3695]
def mixedSigns255 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code255 :
    (directData.mixedMaps[255]!.representative,
      directData.mixedMaps[255]!.pairNumbers,
      directData.mixedMaps[255]!.signs) =
        (4,mixedNumbers255,mixedSigns255) := by
  exact projection_of_list_query directData.mixedMaps 255
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers255,mixedSigns255) (by decide +kernel)

theorem mixed_representative_code255 : directData.mixedMaps[255]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers255 mixedSigns255 mixed_map_data_code255

theorem mixed_numbers_code255 : directData.mixedMaps[255]!.pairNumbers = mixedNumbers255 :=
  map_numbers_of_tuple _ 4 mixedNumbers255 mixedSigns255 mixed_map_data_code255

theorem mixed_signs_code255 : directData.mixedMaps[255]!.signs = mixedSigns255 :=
  map_signs_of_tuple _ 4 mixedNumbers255 mixedSigns255 mixed_map_data_code255

theorem mixed_dimension_code255 :
    ((mixedCoordinates directData).gram 255).dimension = 6 :=
  mixed_dimension_of_queries directData 255 4 6
    mixed_representative_code255 mixed_gram_dimension004

theorem mixed_shape_code255 :
    directData.mixedMaps[255]!.representative < 5 ∧
      directData.mixedMaps[255]!.signs.size = directData.mixedMaps[255]!.pairNumbers.size ∧
      directData.mixedMaps[255]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 255).dimension := by
  apply mixed_shape_of_queries directData 255 4 6
    mixed_representative_code255 (by decide)
  · rw [mixed_signs_code255]
    decide
  · rw [mixed_numbers_code255]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data
