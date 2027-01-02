/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/FactsPart01
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/FactsPart01.holo_map_data_code107
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers107 : Array Nat := #[825, 1351, 1546]
def holoSigns107 : Array Int := #[1, 1, 1]

theorem holo_map_data_code107 :
    (directData.holoMaps[107]!.representative,
      directData.holoMaps[107]!.pairNumbers,
      directData.holoMaps[107]!.signs) =
        (4,holoNumbers107,holoSigns107) := by
  exact projection_of_list_query directData.holoMaps 107
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers107,holoSigns107) (by decide +kernel)

theorem holo_representative_code107 : directData.holoMaps[107]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers107 holoSigns107 holo_map_data_code107

theorem holo_numbers_code107 : directData.holoMaps[107]!.pairNumbers = holoNumbers107 :=
  map_numbers_of_tuple _ 4 holoNumbers107 holoSigns107 holo_map_data_code107

theorem holo_signs_code107 : directData.holoMaps[107]!.signs = holoSigns107 :=
  map_signs_of_tuple _ 4 holoNumbers107 holoSigns107 holo_map_data_code107

theorem holo_dimension_code107 :
    ((holoCoordinates directData).gram 107).dimension = 3 :=
  holo_dimension_of_queries directData 107 4 3
    holo_representative_code107 holo_gram_dimension004

theorem holo_shape_code107 :
    directData.holoMaps[107]!.representative < 5 ∧
      directData.holoMaps[107]!.signs.size = directData.holoMaps[107]!.pairNumbers.size ∧
      directData.holoMaps[107]!.pairNumbers.size =
        ((holoCoordinates directData).gram 107).dimension := by
  apply holo_shape_of_queries directData 107 4 3
    holo_representative_code107 (by decide)
  · rw [holo_signs_code107]
    decide
  · rw [holo_numbers_code107]
    decide
  · exact holo_gram_dimension004

def mixedNumbers107 : Array Nat := #[916, 1651, 1981, 2575, 2905, 3028]
def mixedSigns107 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code107 :
    (directData.mixedMaps[107]!.representative,
      directData.mixedMaps[107]!.pairNumbers,
      directData.mixedMaps[107]!.signs) =
        (4,mixedNumbers107,mixedSigns107) := by
  exact projection_of_list_query directData.mixedMaps 107
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers107,mixedSigns107) (by decide +kernel)

theorem mixed_representative_code107 : directData.mixedMaps[107]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers107 mixedSigns107 mixed_map_data_code107

theorem mixed_numbers_code107 : directData.mixedMaps[107]!.pairNumbers = mixedNumbers107 :=
  map_numbers_of_tuple _ 4 mixedNumbers107 mixedSigns107 mixed_map_data_code107

theorem mixed_signs_code107 : directData.mixedMaps[107]!.signs = mixedSigns107 :=
  map_signs_of_tuple _ 4 mixedNumbers107 mixedSigns107 mixed_map_data_code107

theorem mixed_dimension_code107 :
    ((mixedCoordinates directData).gram 107).dimension = 6 :=
  mixed_dimension_of_queries directData 107 4 6
    mixed_representative_code107 mixed_gram_dimension004

theorem mixed_shape_code107 :
    directData.mixedMaps[107]!.representative < 5 ∧
      directData.mixedMaps[107]!.signs.size = directData.mixedMaps[107]!.pairNumbers.size ∧
      directData.mixedMaps[107]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 107).dimension := by
  apply mixed_shape_of_queries directData 107 4 6
    mixed_representative_code107 (by decide)
  · rw [mixed_signs_code107]
    decide
  · rw [mixed_numbers_code107]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers108 : Array Nat := #[101, 531, 588, 648, 703, 356, 814, 1200, 1014]
def holoSigns108 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem holo_map_data_code108 :
    (directData.holoMaps[108]!.representative,
      directData.holoMaps[108]!.pairNumbers,
      directData.holoMaps[108]!.signs) =
        (3,holoNumbers108,holoSigns108) := by
  exact projection_of_list_query directData.holoMaps 108
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers108,holoSigns108) (by decide +kernel)

theorem holo_representative_code108 : directData.holoMaps[108]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers108 holoSigns108 holo_map_data_code108

theorem holo_numbers_code108 : directData.holoMaps[108]!.pairNumbers = holoNumbers108 :=
  map_numbers_of_tuple _ 3 holoNumbers108 holoSigns108 holo_map_data_code108

theorem holo_signs_code108 : directData.holoMaps[108]!.signs = holoSigns108 :=
  map_signs_of_tuple _ 3 holoNumbers108 holoSigns108 holo_map_data_code108

theorem holo_dimension_code108 :
    ((holoCoordinates directData).gram 108).dimension = 9 :=
  holo_dimension_of_queries directData 108 3 9
    holo_representative_code108 holo_gram_dimension003

theorem holo_shape_code108 :
    directData.holoMaps[108]!.representative < 5 ∧
      directData.holoMaps[108]!.signs.size = directData.holoMaps[108]!.pairNumbers.size ∧
      directData.holoMaps[108]!.pairNumbers.size =
        ((holoCoordinates directData).gram 108).dimension := by
  apply holo_shape_of_queries directData 108 3 9
    holo_representative_code108 (by decide)
  · rw [holo_signs_code108]
    decide
  · rw [holo_numbers_code108]
    decide
  · exact holo_gram_dimension003

def mixedNumbers108 : Array Nat := #[102, 567, 633, 703, 769, 371, 905, 2019, 2085, 2155, 2221, 2346, 2291, 2417, 1629, 1893, 1167, 1431]
def mixedSigns108 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code108 :
    (directData.mixedMaps[108]!.representative,
      directData.mixedMaps[108]!.pairNumbers,
      directData.mixedMaps[108]!.signs) =
        (3,mixedNumbers108,mixedSigns108) := by
  exact projection_of_list_query directData.mixedMaps 108
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers108,mixedSigns108) (by decide +kernel)

theorem mixed_representative_code108 : directData.mixedMaps[108]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers108 mixedSigns108 mixed_map_data_code108

theorem mixed_numbers_code108 : directData.mixedMaps[108]!.pairNumbers = mixedNumbers108 :=
  map_numbers_of_tuple _ 3 mixedNumbers108 mixedSigns108 mixed_map_data_code108

theorem mixed_signs_code108 : directData.mixedMaps[108]!.signs = mixedSigns108 :=
  map_signs_of_tuple _ 3 mixedNumbers108 mixedSigns108 mixed_map_data_code108

theorem mixed_dimension_code108 :
    ((mixedCoordinates directData).gram 108).dimension = 18 :=
  mixed_dimension_of_queries directData 108 3 18
    mixed_representative_code108 mixed_gram_dimension003

theorem mixed_shape_code108 :
    directData.mixedMaps[108]!.representative < 5 ∧
      directData.mixedMaps[108]!.signs.size = directData.mixedMaps[108]!.pairNumbers.size ∧
      directData.mixedMaps[108]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 108).dimension := by
  apply mixed_shape_of_queries directData 108 3 18
    mixed_representative_code108 (by decide)
  · rw [mixed_signs_code108]
    decide
  · rw [mixed_numbers_code108]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers109 : Array Nat := #[604, 1623, 1753]
def holoSigns109 : Array Int := #[1, 1, 1]

theorem holo_map_data_code109 :
    (directData.holoMaps[109]!.representative,
      directData.holoMaps[109]!.pairNumbers,
      directData.holoMaps[109]!.signs) =
        (4,holoNumbers109,holoSigns109) := by
  exact projection_of_list_query directData.holoMaps 109
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers109,holoSigns109) (by decide +kernel)

theorem holo_representative_code109 : directData.holoMaps[109]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers109 holoSigns109 holo_map_data_code109

theorem holo_numbers_code109 : directData.holoMaps[109]!.pairNumbers = holoNumbers109 :=
  map_numbers_of_tuple _ 4 holoNumbers109 holoSigns109 holo_map_data_code109

theorem holo_signs_code109 : directData.holoMaps[109]!.signs = holoSigns109 :=
  map_signs_of_tuple _ 4 holoNumbers109 holoSigns109 holo_map_data_code109

theorem holo_dimension_code109 :
    ((holoCoordinates directData).gram 109).dimension = 3 :=
  holo_dimension_of_queries directData 109 4 3
    holo_representative_code109 holo_gram_dimension004

theorem holo_shape_code109 :
    directData.holoMaps[109]!.representative < 5 ∧
      directData.holoMaps[109]!.signs.size = directData.holoMaps[109]!.pairNumbers.size ∧
      directData.holoMaps[109]!.pairNumbers.size =
        ((holoCoordinates directData).gram 109).dimension := by
  apply holo_shape_of_queries directData 109 4 3
    holo_representative_code109 (by decide)
  · rw [holo_signs_code109]
    decide
  · rw [holo_numbers_code109]
    decide
  · exact holo_gram_dimension004

def mixedNumbers109 : Array Nat := #[649, 2119, 2383, 2581, 2845, 3091]
def mixedSigns109 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code109 :
    (directData.mixedMaps[109]!.representative,
      directData.mixedMaps[109]!.pairNumbers,
      directData.mixedMaps[109]!.signs) =
        (4,mixedNumbers109,mixedSigns109) := by
  exact projection_of_list_query directData.mixedMaps 109
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers109,mixedSigns109) (by decide +kernel)

theorem mixed_representative_code109 : directData.mixedMaps[109]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers109 mixedSigns109 mixed_map_data_code109

theorem mixed_numbers_code109 : directData.mixedMaps[109]!.pairNumbers = mixedNumbers109 :=
  map_numbers_of_tuple _ 4 mixedNumbers109 mixedSigns109 mixed_map_data_code109

theorem mixed_signs_code109 : directData.mixedMaps[109]!.signs = mixedSigns109 :=
  map_signs_of_tuple _ 4 mixedNumbers109 mixedSigns109 mixed_map_data_code109

theorem mixed_dimension_code109 :
    ((mixedCoordinates directData).gram 109).dimension = 6 :=
  mixed_dimension_of_queries directData 109 4 6
    mixed_representative_code109 mixed_gram_dimension004

theorem mixed_shape_code109 :
    directData.mixedMaps[109]!.representative < 5 ∧
      directData.mixedMaps[109]!.signs.size = directData.mixedMaps[109]!.pairNumbers.size ∧
      directData.mixedMaps[109]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 109).dimension := by
  apply mixed_shape_of_queries directData 109 4 6
    mixed_representative_code109 (by decide)
  · rw [mixed_signs_code109]
    decide
  · rw [mixed_numbers_code109]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers110 : Array Nat := #[94, 524, 581, 641, 696, 349, 807, 1021, 1207]
def holoSigns110 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem holo_map_data_code110 :
    (directData.holoMaps[110]!.representative,
      directData.holoMaps[110]!.pairNumbers,
      directData.holoMaps[110]!.signs) =
        (3,holoNumbers110,holoSigns110) := by
  exact projection_of_list_query directData.holoMaps 110
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers110,holoSigns110) (by decide +kernel)

theorem holo_representative_code110 : directData.holoMaps[110]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers110 holoSigns110 holo_map_data_code110

theorem holo_numbers_code110 : directData.holoMaps[110]!.pairNumbers = holoNumbers110 :=
  map_numbers_of_tuple _ 3 holoNumbers110 holoSigns110 holo_map_data_code110

theorem holo_signs_code110 : directData.holoMaps[110]!.signs = holoSigns110 :=
  map_signs_of_tuple _ 3 holoNumbers110 holoSigns110 holo_map_data_code110

theorem holo_dimension_code110 :
    ((holoCoordinates directData).gram 110).dimension = 9 :=
  holo_dimension_of_queries directData 110 3 9
    holo_representative_code110 holo_gram_dimension003

theorem holo_shape_code110 :
    directData.holoMaps[110]!.representative < 5 ∧
      directData.holoMaps[110]!.signs.size = directData.holoMaps[110]!.pairNumbers.size ∧
      directData.holoMaps[110]!.pairNumbers.size =
        ((holoCoordinates directData).gram 110).dimension := by
  apply holo_shape_of_queries directData 110 3 9
    holo_representative_code110 (by decide)
  · rw [holo_signs_code110]
    decide
  · rw [holo_numbers_code110]
    decide
  · exact holo_gram_dimension003

def mixedNumbers110 : Array Nat := #[95, 560, 626, 696, 762, 364, 898, 1550, 1616, 1686, 1752, 1877, 1822, 1948, 1174, 1438, 2098, 2362]
def mixedSigns110 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code110 :
    (directData.mixedMaps[110]!.representative,
      directData.mixedMaps[110]!.pairNumbers,
      directData.mixedMaps[110]!.signs) =
        (3,mixedNumbers110,mixedSigns110) := by
  exact projection_of_list_query directData.mixedMaps 110
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers110,mixedSigns110) (by decide +kernel)

theorem mixed_representative_code110 : directData.mixedMaps[110]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers110 mixedSigns110 mixed_map_data_code110

theorem mixed_numbers_code110 : directData.mixedMaps[110]!.pairNumbers = mixedNumbers110 :=
  map_numbers_of_tuple _ 3 mixedNumbers110 mixedSigns110 mixed_map_data_code110

theorem mixed_signs_code110 : directData.mixedMaps[110]!.signs = mixedSigns110 :=
  map_signs_of_tuple _ 3 mixedNumbers110 mixedSigns110 mixed_map_data_code110

theorem mixed_dimension_code110 :
    ((mixedCoordinates directData).gram 110).dimension = 18 :=
  mixed_dimension_of_queries directData 110 3 18
    mixed_representative_code110 mixed_gram_dimension003

theorem mixed_shape_code110 :
    directData.mixedMaps[110]!.representative < 5 ∧
      directData.mixedMaps[110]!.signs.size = directData.mixedMaps[110]!.pairNumbers.size ∧
      directData.mixedMaps[110]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 110).dimension := by
  apply mixed_shape_of_queries directData 110 3 18
    mixed_representative_code110 (by decide)
  · rw [mixed_signs_code110]
    decide
  · rw [mixed_numbers_code110]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers111 : Array Nat := #[603, 1350, 1508]
def holoSigns111 : Array Int := #[1, 1, 1]

theorem holo_map_data_code111 :
    (directData.holoMaps[111]!.representative,
      directData.holoMaps[111]!.pairNumbers,
      directData.holoMaps[111]!.signs) =
        (4,holoNumbers111,holoSigns111) := by
  exact projection_of_list_query directData.holoMaps 111
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers111,holoSigns111) (by decide +kernel)

theorem holo_representative_code111 : directData.holoMaps[111]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers111 holoSigns111 holo_map_data_code111

theorem holo_numbers_code111 : directData.holoMaps[111]!.pairNumbers = holoNumbers111 :=
  map_numbers_of_tuple _ 4 holoNumbers111 holoSigns111 holo_map_data_code111

theorem holo_signs_code111 : directData.holoMaps[111]!.signs = holoSigns111 :=
  map_signs_of_tuple _ 4 holoNumbers111 holoSigns111 holo_map_data_code111

theorem holo_dimension_code111 :
    ((holoCoordinates directData).gram 111).dimension = 3 :=
  holo_dimension_of_queries directData 111 4 3
    holo_representative_code111 holo_gram_dimension004

theorem holo_shape_code111 :
    directData.holoMaps[111]!.representative < 5 ∧
      directData.holoMaps[111]!.signs.size = directData.holoMaps[111]!.pairNumbers.size ∧
      directData.holoMaps[111]!.pairNumbers.size =
        ((holoCoordinates directData).gram 111).dimension := by
  apply holo_shape_of_queries directData 111 4 3
    holo_representative_code111 (by decide)
  · rw [holo_signs_code111]
    decide
  · rw [holo_numbers_code111]
    decide
  · exact holo_gram_dimension004

def mixedNumbers111 : Array Nat := #[648, 1650, 1914, 2574, 2838, 3024]
def mixedSigns111 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code111 :
    (directData.mixedMaps[111]!.representative,
      directData.mixedMaps[111]!.pairNumbers,
      directData.mixedMaps[111]!.signs) =
        (4,mixedNumbers111,mixedSigns111) := by
  exact projection_of_list_query directData.mixedMaps 111
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers111,mixedSigns111) (by decide +kernel)

theorem mixed_representative_code111 : directData.mixedMaps[111]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers111 mixedSigns111 mixed_map_data_code111

theorem mixed_numbers_code111 : directData.mixedMaps[111]!.pairNumbers = mixedNumbers111 :=
  map_numbers_of_tuple _ 4 mixedNumbers111 mixedSigns111 mixed_map_data_code111

theorem mixed_signs_code111 : directData.mixedMaps[111]!.signs = mixedSigns111 :=
  map_signs_of_tuple _ 4 mixedNumbers111 mixedSigns111 mixed_map_data_code111

theorem mixed_dimension_code111 :
    ((mixedCoordinates directData).gram 111).dimension = 6 :=
  mixed_dimension_of_queries directData 111 4 6
    mixed_representative_code111 mixed_gram_dimension004

theorem mixed_shape_code111 :
    directData.mixedMaps[111]!.representative < 5 ∧
      directData.mixedMaps[111]!.signs.size = directData.mixedMaps[111]!.pairNumbers.size ∧
      directData.mixedMaps[111]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 111).dimension := by
  apply mixed_shape_of_queries directData 111 4 6
    mixed_representative_code111 (by decide)
  · rw [mixed_signs_code111]
    decide
  · rw [mixed_numbers_code111]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data
