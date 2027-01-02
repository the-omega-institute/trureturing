/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/FactsPart00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/FactsPart00.holo_map_data_code240
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers240 : Array Nat := #[951, 1713, 1806]
def holoSigns240 : Array Int := #[1, 1, 1]

theorem holo_map_data_code240 :
    (directData.holoMaps[240]!.representative,
      directData.holoMaps[240]!.pairNumbers,
      directData.holoMaps[240]!.signs) =
        (4,holoNumbers240,holoSigns240) := by
  exact projection_of_list_query directData.holoMaps 240
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers240,holoSigns240) (by decide +kernel)

theorem holo_representative_code240 : directData.holoMaps[240]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers240 holoSigns240 holo_map_data_code240

theorem holo_numbers_code240 : directData.holoMaps[240]!.pairNumbers = holoNumbers240 :=
  map_numbers_of_tuple _ 4 holoNumbers240 holoSigns240 holo_map_data_code240

theorem holo_signs_code240 : directData.holoMaps[240]!.signs = holoSigns240 :=
  map_signs_of_tuple _ 4 holoNumbers240 holoSigns240 holo_map_data_code240

theorem holo_dimension_code240 :
    ((holoCoordinates directData).gram 240).dimension = 3 :=
  holo_dimension_of_queries directData 240 4 3
    holo_representative_code240 holo_gram_dimension004

theorem holo_shape_code240 :
    directData.holoMaps[240]!.representative < 5 ∧
      directData.holoMaps[240]!.signs.size = directData.holoMaps[240]!.pairNumbers.size ∧
      directData.holoMaps[240]!.pairNumbers.size =
        ((holoCoordinates directData).gram 240).dimension := by
  apply holo_shape_of_queries directData 240 4 3
    holo_representative_code240 (by decide)
  · rw [holo_signs_code240]
    decide
  · rw [holo_numbers_code240]
    decide
  · exact holo_gram_dimension004

def mixedNumbers240 : Array Nat := #[1071, 2274, 2472, 4056, 4254, 4437]
def mixedSigns240 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code240 :
    (directData.mixedMaps[240]!.representative,
      directData.mixedMaps[240]!.pairNumbers,
      directData.mixedMaps[240]!.signs) =
        (4,mixedNumbers240,mixedSigns240) := by
  exact projection_of_list_query directData.mixedMaps 240
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers240,mixedSigns240) (by decide +kernel)

theorem mixed_representative_code240 : directData.mixedMaps[240]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers240 mixedSigns240 mixed_map_data_code240

theorem mixed_numbers_code240 : directData.mixedMaps[240]!.pairNumbers = mixedNumbers240 :=
  map_numbers_of_tuple _ 4 mixedNumbers240 mixedSigns240 mixed_map_data_code240

theorem mixed_signs_code240 : directData.mixedMaps[240]!.signs = mixedSigns240 :=
  map_signs_of_tuple _ 4 mixedNumbers240 mixedSigns240 mixed_map_data_code240

theorem mixed_dimension_code240 :
    ((mixedCoordinates directData).gram 240).dimension = 6 :=
  mixed_dimension_of_queries directData 240 4 6
    mixed_representative_code240 mixed_gram_dimension004

theorem mixed_shape_code240 :
    directData.mixedMaps[240]!.representative < 5 ∧
      directData.mixedMaps[240]!.signs.size = directData.mixedMaps[240]!.pairNumbers.size ∧
      directData.mixedMaps[240]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 240).dimension := by
  apply mixed_shape_of_queries directData 240 4 6
    mixed_representative_code240 (by decide)
  · rw [mixed_signs_code240]
    decide
  · rw [mixed_numbers_code240]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers241 : Array Nat := #[941, 1703, 1796]
def holoSigns241 : Array Int := #[1, 1, 1]

theorem holo_map_data_code241 :
    (directData.holoMaps[241]!.representative,
      directData.holoMaps[241]!.pairNumbers,
      directData.holoMaps[241]!.signs) =
        (4,holoNumbers241,holoSigns241) := by
  exact projection_of_list_query directData.holoMaps 241
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers241,holoSigns241) (by decide +kernel)

theorem holo_representative_code241 : directData.holoMaps[241]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers241 holoSigns241 holo_map_data_code241

theorem holo_numbers_code241 : directData.holoMaps[241]!.pairNumbers = holoNumbers241 :=
  map_numbers_of_tuple _ 4 holoNumbers241 holoSigns241 holo_map_data_code241

theorem holo_signs_code241 : directData.holoMaps[241]!.signs = holoSigns241 :=
  map_signs_of_tuple _ 4 holoNumbers241 holoSigns241 holo_map_data_code241

theorem holo_dimension_code241 :
    ((holoCoordinates directData).gram 241).dimension = 3 :=
  holo_dimension_of_queries directData 241 4 3
    holo_representative_code241 holo_gram_dimension004

theorem holo_shape_code241 :
    directData.holoMaps[241]!.representative < 5 ∧
      directData.holoMaps[241]!.signs.size = directData.holoMaps[241]!.pairNumbers.size ∧
      directData.holoMaps[241]!.pairNumbers.size =
        ((holoCoordinates directData).gram 241).dimension := by
  apply holo_shape_of_queries directData 241 4 3
    holo_representative_code241 (by decide)
  · rw [holo_signs_code241]
    decide
  · rw [holo_numbers_code241]
    decide
  · exact holo_gram_dimension004

def mixedNumbers241 : Array Nat := #[1061, 2264, 2462, 3386, 3584, 3767]
def mixedSigns241 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code241 :
    (directData.mixedMaps[241]!.representative,
      directData.mixedMaps[241]!.pairNumbers,
      directData.mixedMaps[241]!.signs) =
        (4,mixedNumbers241,mixedSigns241) := by
  exact projection_of_list_query directData.mixedMaps 241
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers241,mixedSigns241) (by decide +kernel)

theorem mixed_representative_code241 : directData.mixedMaps[241]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers241 mixedSigns241 mixed_map_data_code241

theorem mixed_numbers_code241 : directData.mixedMaps[241]!.pairNumbers = mixedNumbers241 :=
  map_numbers_of_tuple _ 4 mixedNumbers241 mixedSigns241 mixed_map_data_code241

theorem mixed_signs_code241 : directData.mixedMaps[241]!.signs = mixedSigns241 :=
  map_signs_of_tuple _ 4 mixedNumbers241 mixedSigns241 mixed_map_data_code241

theorem mixed_dimension_code241 :
    ((mixedCoordinates directData).gram 241).dimension = 6 :=
  mixed_dimension_of_queries directData 241 4 6
    mixed_representative_code241 mixed_gram_dimension004

theorem mixed_shape_code241 :
    directData.mixedMaps[241]!.representative < 5 ∧
      directData.mixedMaps[241]!.signs.size = directData.mixedMaps[241]!.pairNumbers.size ∧
      directData.mixedMaps[241]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 241).dimension := by
  apply mixed_shape_of_queries directData 241 4 6
    mixed_representative_code241 (by decide)
  · rw [mixed_signs_code241]
    decide
  · rw [mixed_numbers_code241]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers242 : Array Nat := #[950, 1454, 1568]
def holoSigns242 : Array Int := #[1, 1, 1]

theorem holo_map_data_code242 :
    (directData.holoMaps[242]!.representative,
      directData.holoMaps[242]!.pairNumbers,
      directData.holoMaps[242]!.signs) =
        (4,holoNumbers242,holoSigns242) := by
  exact projection_of_list_query directData.holoMaps 242
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers242,holoSigns242) (by decide +kernel)

theorem holo_representative_code242 : directData.holoMaps[242]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers242 holoSigns242 holo_map_data_code242

theorem holo_numbers_code242 : directData.holoMaps[242]!.pairNumbers = holoNumbers242 :=
  map_numbers_of_tuple _ 4 holoNumbers242 holoSigns242 holo_map_data_code242

theorem holo_signs_code242 : directData.holoMaps[242]!.signs = holoSigns242 :=
  map_signs_of_tuple _ 4 holoNumbers242 holoSigns242 holo_map_data_code242

theorem holo_dimension_code242 :
    ((holoCoordinates directData).gram 242).dimension = 3 :=
  holo_dimension_of_queries directData 242 4 3
    holo_representative_code242 holo_gram_dimension004

theorem holo_shape_code242 :
    directData.holoMaps[242]!.representative < 5 ∧
      directData.holoMaps[242]!.signs.size = directData.holoMaps[242]!.pairNumbers.size ∧
      directData.holoMaps[242]!.pairNumbers.size =
        ((holoCoordinates directData).gram 242).dimension := by
  apply holo_shape_of_queries directData 242 4 3
    holo_representative_code242 (by decide)
  · rw [holo_signs_code242]
    decide
  · rw [holo_numbers_code242]
    decide
  · exact holo_gram_dimension004

def mixedNumbers242 : Array Nat := #[1070, 1805, 2003, 4049, 4247, 4370]
def mixedSigns242 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code242 :
    (directData.mixedMaps[242]!.representative,
      directData.mixedMaps[242]!.pairNumbers,
      directData.mixedMaps[242]!.signs) =
        (4,mixedNumbers242,mixedSigns242) := by
  exact projection_of_list_query directData.mixedMaps 242
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers242,mixedSigns242) (by decide +kernel)

theorem mixed_representative_code242 : directData.mixedMaps[242]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers242 mixedSigns242 mixed_map_data_code242

theorem mixed_numbers_code242 : directData.mixedMaps[242]!.pairNumbers = mixedNumbers242 :=
  map_numbers_of_tuple _ 4 mixedNumbers242 mixedSigns242 mixed_map_data_code242

theorem mixed_signs_code242 : directData.mixedMaps[242]!.signs = mixedSigns242 :=
  map_signs_of_tuple _ 4 mixedNumbers242 mixedSigns242 mixed_map_data_code242

theorem mixed_dimension_code242 :
    ((mixedCoordinates directData).gram 242).dimension = 6 :=
  mixed_dimension_of_queries directData 242 4 6
    mixed_representative_code242 mixed_gram_dimension004

theorem mixed_shape_code242 :
    directData.mixedMaps[242]!.representative < 5 ∧
      directData.mixedMaps[242]!.signs.size = directData.mixedMaps[242]!.pairNumbers.size ∧
      directData.mixedMaps[242]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 242).dimension := by
  apply mixed_shape_of_queries directData 242 4 6
    mixed_representative_code242 (by decide)
  · rw [mixed_signs_code242]
    decide
  · rw [mixed_numbers_code242]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers243 : Array Nat := #[940, 1444, 1558]
def holoSigns243 : Array Int := #[1, 1, 1]

theorem holo_map_data_code243 :
    (directData.holoMaps[243]!.representative,
      directData.holoMaps[243]!.pairNumbers,
      directData.holoMaps[243]!.signs) =
        (4,holoNumbers243,holoSigns243) := by
  exact projection_of_list_query directData.holoMaps 243
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers243,holoSigns243) (by decide +kernel)

theorem holo_representative_code243 : directData.holoMaps[243]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers243 holoSigns243 holo_map_data_code243

theorem holo_numbers_code243 : directData.holoMaps[243]!.pairNumbers = holoNumbers243 :=
  map_numbers_of_tuple _ 4 holoNumbers243 holoSigns243 holo_map_data_code243

theorem holo_signs_code243 : directData.holoMaps[243]!.signs = holoSigns243 :=
  map_signs_of_tuple _ 4 holoNumbers243 holoSigns243 holo_map_data_code243

theorem holo_dimension_code243 :
    ((holoCoordinates directData).gram 243).dimension = 3 :=
  holo_dimension_of_queries directData 243 4 3
    holo_representative_code243 holo_gram_dimension004

theorem holo_shape_code243 :
    directData.holoMaps[243]!.representative < 5 ∧
      directData.holoMaps[243]!.signs.size = directData.holoMaps[243]!.pairNumbers.size ∧
      directData.holoMaps[243]!.pairNumbers.size =
        ((holoCoordinates directData).gram 243).dimension := by
  apply holo_shape_of_queries directData 243 4 3
    holo_representative_code243 (by decide)
  · rw [holo_signs_code243]
    decide
  · rw [holo_numbers_code243]
    decide
  · exact holo_gram_dimension004

def mixedNumbers243 : Array Nat := #[1060, 1795, 1993, 3379, 3577, 3700]
def mixedSigns243 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code243 :
    (directData.mixedMaps[243]!.representative,
      directData.mixedMaps[243]!.pairNumbers,
      directData.mixedMaps[243]!.signs) =
        (4,mixedNumbers243,mixedSigns243) := by
  exact projection_of_list_query directData.mixedMaps 243
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers243,mixedSigns243) (by decide +kernel)

theorem mixed_representative_code243 : directData.mixedMaps[243]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers243 mixedSigns243 mixed_map_data_code243

theorem mixed_numbers_code243 : directData.mixedMaps[243]!.pairNumbers = mixedNumbers243 :=
  map_numbers_of_tuple _ 4 mixedNumbers243 mixedSigns243 mixed_map_data_code243

theorem mixed_signs_code243 : directData.mixedMaps[243]!.signs = mixedSigns243 :=
  map_signs_of_tuple _ 4 mixedNumbers243 mixedSigns243 mixed_map_data_code243

theorem mixed_dimension_code243 :
    ((mixedCoordinates directData).gram 243).dimension = 6 :=
  mixed_dimension_of_queries directData 243 4 6
    mixed_representative_code243 mixed_gram_dimension004

theorem mixed_shape_code243 :
    directData.mixedMaps[243]!.representative < 5 ∧
      directData.mixedMaps[243]!.signs.size = directData.mixedMaps[243]!.pairNumbers.size ∧
      directData.mixedMaps[243]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 243).dimension := by
  apply mixed_shape_of_queries directData 243 4 6
    mixed_representative_code243 (by decide)
  · rw [mixed_signs_code243]
    decide
  · rw [mixed_numbers_code243]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers244 : Array Nat := #[737, 1712, 1775]
def holoSigns244 : Array Int := #[1, 1, 1]

theorem holo_map_data_code244 :
    (directData.holoMaps[244]!.representative,
      directData.holoMaps[244]!.pairNumbers,
      directData.holoMaps[244]!.signs) =
        (4,holoNumbers244,holoSigns244) := by
  exact projection_of_list_query directData.holoMaps 244
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers244,holoSigns244) (by decide +kernel)

theorem holo_representative_code244 : directData.holoMaps[244]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers244 holoSigns244 holo_map_data_code244

theorem holo_numbers_code244 : directData.holoMaps[244]!.pairNumbers = holoNumbers244 :=
  map_numbers_of_tuple _ 4 holoNumbers244 holoSigns244 holo_map_data_code244

theorem holo_signs_code244 : directData.holoMaps[244]!.signs = holoSigns244 :=
  map_signs_of_tuple _ 4 holoNumbers244 holoSigns244 holo_map_data_code244

theorem holo_dimension_code244 :
    ((holoCoordinates directData).gram 244).dimension = 3 :=
  holo_dimension_of_queries directData 244 4 3
    holo_representative_code244 holo_gram_dimension004

theorem holo_shape_code244 :
    directData.holoMaps[244]!.representative < 5 ∧
      directData.holoMaps[244]!.signs.size = directData.holoMaps[244]!.pairNumbers.size ∧
      directData.holoMaps[244]!.pairNumbers.size =
        ((holoCoordinates directData).gram 244).dimension := by
  apply holo_shape_of_queries directData 244 4 3
    holo_representative_code244 (by decide)
  · rw [holo_signs_code244]
    decide
  · rw [holo_numbers_code244]
    decide
  · exact holo_gram_dimension004

def mixedNumbers244 : Array Nat := #[803, 2273, 2405, 4055, 4187, 4433]
def mixedSigns244 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code244 :
    (directData.mixedMaps[244]!.representative,
      directData.mixedMaps[244]!.pairNumbers,
      directData.mixedMaps[244]!.signs) =
        (4,mixedNumbers244,mixedSigns244) := by
  exact projection_of_list_query directData.mixedMaps 244
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers244,mixedSigns244) (by decide +kernel)

theorem mixed_representative_code244 : directData.mixedMaps[244]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers244 mixedSigns244 mixed_map_data_code244

theorem mixed_numbers_code244 : directData.mixedMaps[244]!.pairNumbers = mixedNumbers244 :=
  map_numbers_of_tuple _ 4 mixedNumbers244 mixedSigns244 mixed_map_data_code244

theorem mixed_signs_code244 : directData.mixedMaps[244]!.signs = mixedSigns244 :=
  map_signs_of_tuple _ 4 mixedNumbers244 mixedSigns244 mixed_map_data_code244

theorem mixed_dimension_code244 :
    ((mixedCoordinates directData).gram 244).dimension = 6 :=
  mixed_dimension_of_queries directData 244 4 6
    mixed_representative_code244 mixed_gram_dimension004

theorem mixed_shape_code244 :
    directData.mixedMaps[244]!.representative < 5 ∧
      directData.mixedMaps[244]!.signs.size = directData.mixedMaps[244]!.pairNumbers.size ∧
      directData.mixedMaps[244]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 244).dimension := by
  apply mixed_shape_of_queries directData 244 4 6
    mixed_representative_code244 (by decide)
  · rw [mixed_signs_code244]
    decide
  · rw [mixed_numbers_code244]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers245 : Array Nat := #[727, 1702, 1765]
def holoSigns245 : Array Int := #[1, 1, 1]

theorem holo_map_data_code245 :
    (directData.holoMaps[245]!.representative,
      directData.holoMaps[245]!.pairNumbers,
      directData.holoMaps[245]!.signs) =
        (4,holoNumbers245,holoSigns245) := by
  exact projection_of_list_query directData.holoMaps 245
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers245,holoSigns245) (by decide +kernel)

theorem holo_representative_code245 : directData.holoMaps[245]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers245 holoSigns245 holo_map_data_code245

theorem holo_numbers_code245 : directData.holoMaps[245]!.pairNumbers = holoNumbers245 :=
  map_numbers_of_tuple _ 4 holoNumbers245 holoSigns245 holo_map_data_code245

theorem holo_signs_code245 : directData.holoMaps[245]!.signs = holoSigns245 :=
  map_signs_of_tuple _ 4 holoNumbers245 holoSigns245 holo_map_data_code245

theorem holo_dimension_code245 :
    ((holoCoordinates directData).gram 245).dimension = 3 :=
  holo_dimension_of_queries directData 245 4 3
    holo_representative_code245 holo_gram_dimension004

theorem holo_shape_code245 :
    directData.holoMaps[245]!.representative < 5 ∧
      directData.holoMaps[245]!.signs.size = directData.holoMaps[245]!.pairNumbers.size ∧
      directData.holoMaps[245]!.pairNumbers.size =
        ((holoCoordinates directData).gram 245).dimension := by
  apply holo_shape_of_queries directData 245 4 3
    holo_representative_code245 (by decide)
  · rw [holo_signs_code245]
    decide
  · rw [holo_numbers_code245]
    decide
  · exact holo_gram_dimension004

def mixedNumbers245 : Array Nat := #[793, 2263, 2395, 3385, 3517, 3763]
def mixedSigns245 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code245 :
    (directData.mixedMaps[245]!.representative,
      directData.mixedMaps[245]!.pairNumbers,
      directData.mixedMaps[245]!.signs) =
        (4,mixedNumbers245,mixedSigns245) := by
  exact projection_of_list_query directData.mixedMaps 245
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers245,mixedSigns245) (by decide +kernel)

theorem mixed_representative_code245 : directData.mixedMaps[245]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers245 mixedSigns245 mixed_map_data_code245

theorem mixed_numbers_code245 : directData.mixedMaps[245]!.pairNumbers = mixedNumbers245 :=
  map_numbers_of_tuple _ 4 mixedNumbers245 mixedSigns245 mixed_map_data_code245

theorem mixed_signs_code245 : directData.mixedMaps[245]!.signs = mixedSigns245 :=
  map_signs_of_tuple _ 4 mixedNumbers245 mixedSigns245 mixed_map_data_code245

theorem mixed_dimension_code245 :
    ((mixedCoordinates directData).gram 245).dimension = 6 :=
  mixed_dimension_of_queries directData 245 4 6
    mixed_representative_code245 mixed_gram_dimension004

theorem mixed_shape_code245 :
    directData.mixedMaps[245]!.representative < 5 ∧
      directData.mixedMaps[245]!.signs.size = directData.mixedMaps[245]!.pairNumbers.size ∧
      directData.mixedMaps[245]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 245).dimension := by
  apply mixed_shape_of_queries directData 245 4 6
    mixed_representative_code245 (by decide)
  · rw [mixed_signs_code245]
    decide
  · rw [mixed_numbers_code245]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers246 : Array Nat := #[736, 1453, 1530]
def holoSigns246 : Array Int := #[1, 1, 1]

theorem holo_map_data_code246 :
    (directData.holoMaps[246]!.representative,
      directData.holoMaps[246]!.pairNumbers,
      directData.holoMaps[246]!.signs) =
        (4,holoNumbers246,holoSigns246) := by
  exact projection_of_list_query directData.holoMaps 246
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers246,holoSigns246) (by decide +kernel)

theorem holo_representative_code246 : directData.holoMaps[246]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers246 holoSigns246 holo_map_data_code246

theorem holo_numbers_code246 : directData.holoMaps[246]!.pairNumbers = holoNumbers246 :=
  map_numbers_of_tuple _ 4 holoNumbers246 holoSigns246 holo_map_data_code246

theorem holo_signs_code246 : directData.holoMaps[246]!.signs = holoSigns246 :=
  map_signs_of_tuple _ 4 holoNumbers246 holoSigns246 holo_map_data_code246

theorem holo_dimension_code246 :
    ((holoCoordinates directData).gram 246).dimension = 3 :=
  holo_dimension_of_queries directData 246 4 3
    holo_representative_code246 holo_gram_dimension004

theorem holo_shape_code246 :
    directData.holoMaps[246]!.representative < 5 ∧
      directData.holoMaps[246]!.signs.size = directData.holoMaps[246]!.pairNumbers.size ∧
      directData.holoMaps[246]!.pairNumbers.size =
        ((holoCoordinates directData).gram 246).dimension := by
  apply holo_shape_of_queries directData 246 4 3
    holo_representative_code246 (by decide)
  · rw [holo_signs_code246]
    decide
  · rw [holo_numbers_code246]
    decide
  · exact holo_gram_dimension004

def mixedNumbers246 : Array Nat := #[802, 1804, 1936, 4048, 4180, 4366]
def mixedSigns246 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code246 :
    (directData.mixedMaps[246]!.representative,
      directData.mixedMaps[246]!.pairNumbers,
      directData.mixedMaps[246]!.signs) =
        (4,mixedNumbers246,mixedSigns246) := by
  exact projection_of_list_query directData.mixedMaps 246
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers246,mixedSigns246) (by decide +kernel)

theorem mixed_representative_code246 : directData.mixedMaps[246]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers246 mixedSigns246 mixed_map_data_code246

theorem mixed_numbers_code246 : directData.mixedMaps[246]!.pairNumbers = mixedNumbers246 :=
  map_numbers_of_tuple _ 4 mixedNumbers246 mixedSigns246 mixed_map_data_code246

theorem mixed_signs_code246 : directData.mixedMaps[246]!.signs = mixedSigns246 :=
  map_signs_of_tuple _ 4 mixedNumbers246 mixedSigns246 mixed_map_data_code246

theorem mixed_dimension_code246 :
    ((mixedCoordinates directData).gram 246).dimension = 6 :=
  mixed_dimension_of_queries directData 246 4 6
    mixed_representative_code246 mixed_gram_dimension004

theorem mixed_shape_code246 :
    directData.mixedMaps[246]!.representative < 5 ∧
      directData.mixedMaps[246]!.signs.size = directData.mixedMaps[246]!.pairNumbers.size ∧
      directData.mixedMaps[246]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 246).dimension := by
  apply mixed_shape_of_queries directData 246 4 6
    mixed_representative_code246 (by decide)
  · rw [mixed_signs_code246]
    decide
  · rw [mixed_numbers_code246]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers247 : Array Nat := #[726, 1443, 1520]
def holoSigns247 : Array Int := #[1, 1, 1]

theorem holo_map_data_code247 :
    (directData.holoMaps[247]!.representative,
      directData.holoMaps[247]!.pairNumbers,
      directData.holoMaps[247]!.signs) =
        (4,holoNumbers247,holoSigns247) := by
  exact projection_of_list_query directData.holoMaps 247
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers247,holoSigns247) (by decide +kernel)

theorem holo_representative_code247 : directData.holoMaps[247]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers247 holoSigns247 holo_map_data_code247

theorem holo_numbers_code247 : directData.holoMaps[247]!.pairNumbers = holoNumbers247 :=
  map_numbers_of_tuple _ 4 holoNumbers247 holoSigns247 holo_map_data_code247

theorem holo_signs_code247 : directData.holoMaps[247]!.signs = holoSigns247 :=
  map_signs_of_tuple _ 4 holoNumbers247 holoSigns247 holo_map_data_code247

theorem holo_dimension_code247 :
    ((holoCoordinates directData).gram 247).dimension = 3 :=
  holo_dimension_of_queries directData 247 4 3
    holo_representative_code247 holo_gram_dimension004

theorem holo_shape_code247 :
    directData.holoMaps[247]!.representative < 5 ∧
      directData.holoMaps[247]!.signs.size = directData.holoMaps[247]!.pairNumbers.size ∧
      directData.holoMaps[247]!.pairNumbers.size =
        ((holoCoordinates directData).gram 247).dimension := by
  apply holo_shape_of_queries directData 247 4 3
    holo_representative_code247 (by decide)
  · rw [holo_signs_code247]
    decide
  · rw [holo_numbers_code247]
    decide
  · exact holo_gram_dimension004

def mixedNumbers247 : Array Nat := #[792, 1794, 1926, 3378, 3510, 3696]
def mixedSigns247 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code247 :
    (directData.mixedMaps[247]!.representative,
      directData.mixedMaps[247]!.pairNumbers,
      directData.mixedMaps[247]!.signs) =
        (4,mixedNumbers247,mixedSigns247) := by
  exact projection_of_list_query directData.mixedMaps 247
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers247,mixedSigns247) (by decide +kernel)

theorem mixed_representative_code247 : directData.mixedMaps[247]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers247 mixedSigns247 mixed_map_data_code247

theorem mixed_numbers_code247 : directData.mixedMaps[247]!.pairNumbers = mixedNumbers247 :=
  map_numbers_of_tuple _ 4 mixedNumbers247 mixedSigns247 mixed_map_data_code247

theorem mixed_signs_code247 : directData.mixedMaps[247]!.signs = mixedSigns247 :=
  map_signs_of_tuple _ 4 mixedNumbers247 mixedSigns247 mixed_map_data_code247

theorem mixed_dimension_code247 :
    ((mixedCoordinates directData).gram 247).dimension = 6 :=
  mixed_dimension_of_queries directData 247 4 6
    mixed_representative_code247 mixed_gram_dimension004

theorem mixed_shape_code247 :
    directData.mixedMaps[247]!.representative < 5 ∧
      directData.mixedMaps[247]!.signs.size = directData.mixedMaps[247]!.pairNumbers.size ∧
      directData.mixedMaps[247]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 247).dimension := by
  apply mixed_shape_of_queries directData 247 4 6
    mixed_representative_code247 (by decide)
  · rw [mixed_signs_code247]
    decide
  · rw [mixed_numbers_code247]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers248 : Array Nat := #[899, 1679, 1805]
def holoSigns248 : Array Int := #[1, 1, 1]

theorem holo_map_data_code248 :
    (directData.holoMaps[248]!.representative,
      directData.holoMaps[248]!.pairNumbers,
      directData.holoMaps[248]!.signs) =
        (4,holoNumbers248,holoSigns248) := by
  exact projection_of_list_query directData.holoMaps 248
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers248,holoSigns248) (by decide +kernel)

theorem holo_representative_code248 : directData.holoMaps[248]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers248 holoSigns248 holo_map_data_code248

theorem holo_numbers_code248 : directData.holoMaps[248]!.pairNumbers = holoNumbers248 :=
  map_numbers_of_tuple _ 4 holoNumbers248 holoSigns248 holo_map_data_code248

theorem holo_signs_code248 : directData.holoMaps[248]!.signs = holoSigns248 :=
  map_signs_of_tuple _ 4 holoNumbers248 holoSigns248 holo_map_data_code248

theorem holo_dimension_code248 :
    ((holoCoordinates directData).gram 248).dimension = 3 :=
  holo_dimension_of_queries directData 248 4 3
    holo_representative_code248 holo_gram_dimension004

theorem holo_shape_code248 :
    directData.holoMaps[248]!.representative < 5 ∧
      directData.holoMaps[248]!.signs.size = directData.holoMaps[248]!.pairNumbers.size ∧
      directData.holoMaps[248]!.pairNumbers.size =
        ((holoCoordinates directData).gram 248).dimension := by
  apply holo_shape_of_queries directData 248 4 3
    holo_representative_code248 (by decide)
  · rw [holo_signs_code248]
    decide
  · rw [holo_numbers_code248]
    decide
  · exact holo_gram_dimension004

def mixedNumbers248 : Array Nat := #[1004, 2207, 2471, 3989, 4253, 4436]
def mixedSigns248 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code248 :
    (directData.mixedMaps[248]!.representative,
      directData.mixedMaps[248]!.pairNumbers,
      directData.mixedMaps[248]!.signs) =
        (4,mixedNumbers248,mixedSigns248) := by
  exact projection_of_list_query directData.mixedMaps 248
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers248,mixedSigns248) (by decide +kernel)

theorem mixed_representative_code248 : directData.mixedMaps[248]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers248 mixedSigns248 mixed_map_data_code248

theorem mixed_numbers_code248 : directData.mixedMaps[248]!.pairNumbers = mixedNumbers248 :=
  map_numbers_of_tuple _ 4 mixedNumbers248 mixedSigns248 mixed_map_data_code248

theorem mixed_signs_code248 : directData.mixedMaps[248]!.signs = mixedSigns248 :=
  map_signs_of_tuple _ 4 mixedNumbers248 mixedSigns248 mixed_map_data_code248

theorem mixed_dimension_code248 :
    ((mixedCoordinates directData).gram 248).dimension = 6 :=
  mixed_dimension_of_queries directData 248 4 6
    mixed_representative_code248 mixed_gram_dimension004

theorem mixed_shape_code248 :
    directData.mixedMaps[248]!.representative < 5 ∧
      directData.mixedMaps[248]!.signs.size = directData.mixedMaps[248]!.pairNumbers.size ∧
      directData.mixedMaps[248]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 248).dimension := by
  apply mixed_shape_of_queries directData 248 4 6
    mixed_representative_code248 (by decide)
  · rw [mixed_signs_code248]
    decide
  · rw [mixed_numbers_code248]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers249 : Array Nat := #[889, 1669, 1795]
def holoSigns249 : Array Int := #[1, 1, 1]

theorem holo_map_data_code249 :
    (directData.holoMaps[249]!.representative,
      directData.holoMaps[249]!.pairNumbers,
      directData.holoMaps[249]!.signs) =
        (4,holoNumbers249,holoSigns249) := by
  exact projection_of_list_query directData.holoMaps 249
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers249,holoSigns249) (by decide +kernel)

theorem holo_representative_code249 : directData.holoMaps[249]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers249 holoSigns249 holo_map_data_code249

theorem holo_numbers_code249 : directData.holoMaps[249]!.pairNumbers = holoNumbers249 :=
  map_numbers_of_tuple _ 4 holoNumbers249 holoSigns249 holo_map_data_code249

theorem holo_signs_code249 : directData.holoMaps[249]!.signs = holoSigns249 :=
  map_signs_of_tuple _ 4 holoNumbers249 holoSigns249 holo_map_data_code249

theorem holo_dimension_code249 :
    ((holoCoordinates directData).gram 249).dimension = 3 :=
  holo_dimension_of_queries directData 249 4 3
    holo_representative_code249 holo_gram_dimension004

theorem holo_shape_code249 :
    directData.holoMaps[249]!.representative < 5 ∧
      directData.holoMaps[249]!.signs.size = directData.holoMaps[249]!.pairNumbers.size ∧
      directData.holoMaps[249]!.pairNumbers.size =
        ((holoCoordinates directData).gram 249).dimension := by
  apply holo_shape_of_queries directData 249 4 3
    holo_representative_code249 (by decide)
  · rw [holo_signs_code249]
    decide
  · rw [holo_numbers_code249]
    decide
  · exact holo_gram_dimension004

def mixedNumbers249 : Array Nat := #[994, 2197, 2461, 3319, 3583, 3766]
def mixedSigns249 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code249 :
    (directData.mixedMaps[249]!.representative,
      directData.mixedMaps[249]!.pairNumbers,
      directData.mixedMaps[249]!.signs) =
        (4,mixedNumbers249,mixedSigns249) := by
  exact projection_of_list_query directData.mixedMaps 249
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers249,mixedSigns249) (by decide +kernel)

theorem mixed_representative_code249 : directData.mixedMaps[249]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers249 mixedSigns249 mixed_map_data_code249

theorem mixed_numbers_code249 : directData.mixedMaps[249]!.pairNumbers = mixedNumbers249 :=
  map_numbers_of_tuple _ 4 mixedNumbers249 mixedSigns249 mixed_map_data_code249

theorem mixed_signs_code249 : directData.mixedMaps[249]!.signs = mixedSigns249 :=
  map_signs_of_tuple _ 4 mixedNumbers249 mixedSigns249 mixed_map_data_code249

theorem mixed_dimension_code249 :
    ((mixedCoordinates directData).gram 249).dimension = 6 :=
  mixed_dimension_of_queries directData 249 4 6
    mixed_representative_code249 mixed_gram_dimension004

theorem mixed_shape_code249 :
    directData.mixedMaps[249]!.representative < 5 ∧
      directData.mixedMaps[249]!.signs.size = directData.mixedMaps[249]!.pairNumbers.size ∧
      directData.mixedMaps[249]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 249).dimension := by
  apply mixed_shape_of_queries directData 249 4 6
    mixed_representative_code249 (by decide)
  · rw [mixed_signs_code249]
    decide
  · rw [mixed_numbers_code249]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers250 : Array Nat := #[898, 1413, 1567]
def holoSigns250 : Array Int := #[1, 1, 1]

theorem holo_map_data_code250 :
    (directData.holoMaps[250]!.representative,
      directData.holoMaps[250]!.pairNumbers,
      directData.holoMaps[250]!.signs) =
        (4,holoNumbers250,holoSigns250) := by
  exact projection_of_list_query directData.holoMaps 250
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers250,holoSigns250) (by decide +kernel)

theorem holo_representative_code250 : directData.holoMaps[250]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers250 holoSigns250 holo_map_data_code250

theorem holo_numbers_code250 : directData.holoMaps[250]!.pairNumbers = holoNumbers250 :=
  map_numbers_of_tuple _ 4 holoNumbers250 holoSigns250 holo_map_data_code250

theorem holo_signs_code250 : directData.holoMaps[250]!.signs = holoSigns250 :=
  map_signs_of_tuple _ 4 holoNumbers250 holoSigns250 holo_map_data_code250

theorem holo_dimension_code250 :
    ((holoCoordinates directData).gram 250).dimension = 3 :=
  holo_dimension_of_queries directData 250 4 3
    holo_representative_code250 holo_gram_dimension004

theorem holo_shape_code250 :
    directData.holoMaps[250]!.representative < 5 ∧
      directData.holoMaps[250]!.signs.size = directData.holoMaps[250]!.pairNumbers.size ∧
      directData.holoMaps[250]!.pairNumbers.size =
        ((holoCoordinates directData).gram 250).dimension := by
  apply holo_shape_of_queries directData 250 4 3
    holo_representative_code250 (by decide)
  · rw [holo_signs_code250]
    decide
  · rw [holo_numbers_code250]
    decide
  · exact holo_gram_dimension004

def mixedNumbers250 : Array Nat := #[1003, 1738, 2002, 3982, 4246, 4369]
def mixedSigns250 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code250 :
    (directData.mixedMaps[250]!.representative,
      directData.mixedMaps[250]!.pairNumbers,
      directData.mixedMaps[250]!.signs) =
        (4,mixedNumbers250,mixedSigns250) := by
  exact projection_of_list_query directData.mixedMaps 250
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers250,mixedSigns250) (by decide +kernel)

theorem mixed_representative_code250 : directData.mixedMaps[250]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers250 mixedSigns250 mixed_map_data_code250

theorem mixed_numbers_code250 : directData.mixedMaps[250]!.pairNumbers = mixedNumbers250 :=
  map_numbers_of_tuple _ 4 mixedNumbers250 mixedSigns250 mixed_map_data_code250

theorem mixed_signs_code250 : directData.mixedMaps[250]!.signs = mixedSigns250 :=
  map_signs_of_tuple _ 4 mixedNumbers250 mixedSigns250 mixed_map_data_code250

theorem mixed_dimension_code250 :
    ((mixedCoordinates directData).gram 250).dimension = 6 :=
  mixed_dimension_of_queries directData 250 4 6
    mixed_representative_code250 mixed_gram_dimension004

theorem mixed_shape_code250 :
    directData.mixedMaps[250]!.representative < 5 ∧
      directData.mixedMaps[250]!.signs.size = directData.mixedMaps[250]!.pairNumbers.size ∧
      directData.mixedMaps[250]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 250).dimension := by
  apply mixed_shape_of_queries directData 250 4 6
    mixed_representative_code250 (by decide)
  · rw [mixed_signs_code250]
    decide
  · rw [mixed_numbers_code250]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data
