/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code096 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096.holo_rows_code096
   digest: Exact holo_rows_code096 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.HoloCode096.Rows000To013
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.MixedCode096.Rows000To027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.HoloCode097.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.MixedCode097.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.HoloCode098.Rows000To013
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.MixedCode098.Rows000To027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.HoloCode099.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.MixedCode099.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.HoloCode100.Rows000To013
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.MixedCode100.Rows000To027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.HoloCode101.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.MixedCode101.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.HoloCode102.Rows000To013
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.MixedCode102.Rows000To027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.HoloCode103.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.MixedCode103.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.HoloCode104.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.MixedCode104.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.HoloCode105.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.MixedCode105.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.HoloCode106.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.MixedCode106.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.HoloCode107.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.MixedCode107.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.HoloCode108.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.MixedCode108.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.HoloCode109.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.MixedCode109.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.HoloCode110.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.MixedCode110.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.HoloCode111.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.MixedCode111.Rows000To005

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates

theorem holo_map_shape_code096 :
    directData.holoMaps[96]!.representative < 5 ∧
    directData.holoMaps[96]!.signs.size =
      directData.holoMaps[96]!.pairNumbers.size ∧
    directData.holoMaps[96]!.pairNumbers.size =
      ((holoCoordinates directData).gram 96).dimension := by
  exact Codes096Data.holo_shape_code096

theorem holo_rows_code096 :
    ∀ i : Fin ((holoCoordinates directData).gram 96).dimension,
      HoloRowSound directData (96 : Fin 256) i := by
  exact Codes096Data.holo_rows_code096

theorem mixed_map_shape_code096 :
    directData.mixedMaps[96]!.representative < 5 ∧
    directData.mixedMaps[96]!.signs.size =
      directData.mixedMaps[96]!.pairNumbers.size ∧
    directData.mixedMaps[96]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 96).dimension := by
  exact Codes096Data.mixed_shape_code096

theorem mixed_rows_code096 :
    ∀ i : Fin ((mixedCoordinates directData).gram 96).dimension,
      MixedRowSound directData (96 : Fin 256) i := by
  exact Codes096Data.mixed_rows_code096

theorem holo_map_shape_code097 :
    directData.holoMaps[97]!.representative < 5 ∧
    directData.holoMaps[97]!.signs.size =
      directData.holoMaps[97]!.pairNumbers.size ∧
    directData.holoMaps[97]!.pairNumbers.size =
      ((holoCoordinates directData).gram 97).dimension := by
  exact Codes096Data.holo_shape_code097

theorem holo_rows_code097 :
    ∀ i : Fin ((holoCoordinates directData).gram 97).dimension,
      HoloRowSound directData (97 : Fin 256) i := by
  exact Codes096Data.holo_rows_code097

theorem mixed_map_shape_code097 :
    directData.mixedMaps[97]!.representative < 5 ∧
    directData.mixedMaps[97]!.signs.size =
      directData.mixedMaps[97]!.pairNumbers.size ∧
    directData.mixedMaps[97]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 97).dimension := by
  exact Codes096Data.mixed_shape_code097

theorem mixed_rows_code097 :
    ∀ i : Fin ((mixedCoordinates directData).gram 97).dimension,
      MixedRowSound directData (97 : Fin 256) i := by
  exact Codes096Data.mixed_rows_code097

theorem holo_map_shape_code098 :
    directData.holoMaps[98]!.representative < 5 ∧
    directData.holoMaps[98]!.signs.size =
      directData.holoMaps[98]!.pairNumbers.size ∧
    directData.holoMaps[98]!.pairNumbers.size =
      ((holoCoordinates directData).gram 98).dimension := by
  exact Codes096Data.holo_shape_code098

theorem holo_rows_code098 :
    ∀ i : Fin ((holoCoordinates directData).gram 98).dimension,
      HoloRowSound directData (98 : Fin 256) i := by
  exact Codes096Data.holo_rows_code098

theorem mixed_map_shape_code098 :
    directData.mixedMaps[98]!.representative < 5 ∧
    directData.mixedMaps[98]!.signs.size =
      directData.mixedMaps[98]!.pairNumbers.size ∧
    directData.mixedMaps[98]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 98).dimension := by
  exact Codes096Data.mixed_shape_code098

theorem mixed_rows_code098 :
    ∀ i : Fin ((mixedCoordinates directData).gram 98).dimension,
      MixedRowSound directData (98 : Fin 256) i := by
  exact Codes096Data.mixed_rows_code098

theorem holo_map_shape_code099 :
    directData.holoMaps[99]!.representative < 5 ∧
    directData.holoMaps[99]!.signs.size =
      directData.holoMaps[99]!.pairNumbers.size ∧
    directData.holoMaps[99]!.pairNumbers.size =
      ((holoCoordinates directData).gram 99).dimension := by
  exact Codes096Data.holo_shape_code099

theorem holo_rows_code099 :
    ∀ i : Fin ((holoCoordinates directData).gram 99).dimension,
      HoloRowSound directData (99 : Fin 256) i := by
  exact Codes096Data.holo_rows_code099

theorem mixed_map_shape_code099 :
    directData.mixedMaps[99]!.representative < 5 ∧
    directData.mixedMaps[99]!.signs.size =
      directData.mixedMaps[99]!.pairNumbers.size ∧
    directData.mixedMaps[99]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 99).dimension := by
  exact Codes096Data.mixed_shape_code099

theorem mixed_rows_code099 :
    ∀ i : Fin ((mixedCoordinates directData).gram 99).dimension,
      MixedRowSound directData (99 : Fin 256) i := by
  exact Codes096Data.mixed_rows_code099

theorem holo_map_shape_code100 :
    directData.holoMaps[100]!.representative < 5 ∧
    directData.holoMaps[100]!.signs.size =
      directData.holoMaps[100]!.pairNumbers.size ∧
    directData.holoMaps[100]!.pairNumbers.size =
      ((holoCoordinates directData).gram 100).dimension := by
  exact Codes096Data.holo_shape_code100

theorem holo_rows_code100 :
    ∀ i : Fin ((holoCoordinates directData).gram 100).dimension,
      HoloRowSound directData (100 : Fin 256) i := by
  exact Codes096Data.holo_rows_code100

theorem mixed_map_shape_code100 :
    directData.mixedMaps[100]!.representative < 5 ∧
    directData.mixedMaps[100]!.signs.size =
      directData.mixedMaps[100]!.pairNumbers.size ∧
    directData.mixedMaps[100]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 100).dimension := by
  exact Codes096Data.mixed_shape_code100

theorem mixed_rows_code100 :
    ∀ i : Fin ((mixedCoordinates directData).gram 100).dimension,
      MixedRowSound directData (100 : Fin 256) i := by
  exact Codes096Data.mixed_rows_code100

theorem holo_map_shape_code101 :
    directData.holoMaps[101]!.representative < 5 ∧
    directData.holoMaps[101]!.signs.size =
      directData.holoMaps[101]!.pairNumbers.size ∧
    directData.holoMaps[101]!.pairNumbers.size =
      ((holoCoordinates directData).gram 101).dimension := by
  exact Codes096Data.holo_shape_code101

theorem holo_rows_code101 :
    ∀ i : Fin ((holoCoordinates directData).gram 101).dimension,
      HoloRowSound directData (101 : Fin 256) i := by
  exact Codes096Data.holo_rows_code101

theorem mixed_map_shape_code101 :
    directData.mixedMaps[101]!.representative < 5 ∧
    directData.mixedMaps[101]!.signs.size =
      directData.mixedMaps[101]!.pairNumbers.size ∧
    directData.mixedMaps[101]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 101).dimension := by
  exact Codes096Data.mixed_shape_code101

theorem mixed_rows_code101 :
    ∀ i : Fin ((mixedCoordinates directData).gram 101).dimension,
      MixedRowSound directData (101 : Fin 256) i := by
  exact Codes096Data.mixed_rows_code101

theorem holo_map_shape_code102 :
    directData.holoMaps[102]!.representative < 5 ∧
    directData.holoMaps[102]!.signs.size =
      directData.holoMaps[102]!.pairNumbers.size ∧
    directData.holoMaps[102]!.pairNumbers.size =
      ((holoCoordinates directData).gram 102).dimension := by
  exact Codes096Data.holo_shape_code102

theorem holo_rows_code102 :
    ∀ i : Fin ((holoCoordinates directData).gram 102).dimension,
      HoloRowSound directData (102 : Fin 256) i := by
  exact Codes096Data.holo_rows_code102

theorem mixed_map_shape_code102 :
    directData.mixedMaps[102]!.representative < 5 ∧
    directData.mixedMaps[102]!.signs.size =
      directData.mixedMaps[102]!.pairNumbers.size ∧
    directData.mixedMaps[102]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 102).dimension := by
  exact Codes096Data.mixed_shape_code102

theorem mixed_rows_code102 :
    ∀ i : Fin ((mixedCoordinates directData).gram 102).dimension,
      MixedRowSound directData (102 : Fin 256) i := by
  exact Codes096Data.mixed_rows_code102

theorem holo_map_shape_code103 :
    directData.holoMaps[103]!.representative < 5 ∧
    directData.holoMaps[103]!.signs.size =
      directData.holoMaps[103]!.pairNumbers.size ∧
    directData.holoMaps[103]!.pairNumbers.size =
      ((holoCoordinates directData).gram 103).dimension := by
  exact Codes096Data.holo_shape_code103

theorem holo_rows_code103 :
    ∀ i : Fin ((holoCoordinates directData).gram 103).dimension,
      HoloRowSound directData (103 : Fin 256) i := by
  exact Codes096Data.holo_rows_code103

theorem mixed_map_shape_code103 :
    directData.mixedMaps[103]!.representative < 5 ∧
    directData.mixedMaps[103]!.signs.size =
      directData.mixedMaps[103]!.pairNumbers.size ∧
    directData.mixedMaps[103]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 103).dimension := by
  exact Codes096Data.mixed_shape_code103

theorem mixed_rows_code103 :
    ∀ i : Fin ((mixedCoordinates directData).gram 103).dimension,
      MixedRowSound directData (103 : Fin 256) i := by
  exact Codes096Data.mixed_rows_code103

theorem holo_map_shape_code104 :
    directData.holoMaps[104]!.representative < 5 ∧
    directData.holoMaps[104]!.signs.size =
      directData.holoMaps[104]!.pairNumbers.size ∧
    directData.holoMaps[104]!.pairNumbers.size =
      ((holoCoordinates directData).gram 104).dimension := by
  exact Codes096Data.holo_shape_code104

theorem holo_rows_code104 :
    ∀ i : Fin ((holoCoordinates directData).gram 104).dimension,
      HoloRowSound directData (104 : Fin 256) i := by
  exact Codes096Data.holo_rows_code104

theorem mixed_map_shape_code104 :
    directData.mixedMaps[104]!.representative < 5 ∧
    directData.mixedMaps[104]!.signs.size =
      directData.mixedMaps[104]!.pairNumbers.size ∧
    directData.mixedMaps[104]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 104).dimension := by
  exact Codes096Data.mixed_shape_code104

theorem mixed_rows_code104 :
    ∀ i : Fin ((mixedCoordinates directData).gram 104).dimension,
      MixedRowSound directData (104 : Fin 256) i := by
  exact Codes096Data.mixed_rows_code104

theorem holo_map_shape_code105 :
    directData.holoMaps[105]!.representative < 5 ∧
    directData.holoMaps[105]!.signs.size =
      directData.holoMaps[105]!.pairNumbers.size ∧
    directData.holoMaps[105]!.pairNumbers.size =
      ((holoCoordinates directData).gram 105).dimension := by
  exact Codes096Data.holo_shape_code105

theorem holo_rows_code105 :
    ∀ i : Fin ((holoCoordinates directData).gram 105).dimension,
      HoloRowSound directData (105 : Fin 256) i := by
  exact Codes096Data.holo_rows_code105

theorem mixed_map_shape_code105 :
    directData.mixedMaps[105]!.representative < 5 ∧
    directData.mixedMaps[105]!.signs.size =
      directData.mixedMaps[105]!.pairNumbers.size ∧
    directData.mixedMaps[105]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 105).dimension := by
  exact Codes096Data.mixed_shape_code105

theorem mixed_rows_code105 :
    ∀ i : Fin ((mixedCoordinates directData).gram 105).dimension,
      MixedRowSound directData (105 : Fin 256) i := by
  exact Codes096Data.mixed_rows_code105

theorem holo_map_shape_code106 :
    directData.holoMaps[106]!.representative < 5 ∧
    directData.holoMaps[106]!.signs.size =
      directData.holoMaps[106]!.pairNumbers.size ∧
    directData.holoMaps[106]!.pairNumbers.size =
      ((holoCoordinates directData).gram 106).dimension := by
  exact Codes096Data.holo_shape_code106

theorem holo_rows_code106 :
    ∀ i : Fin ((holoCoordinates directData).gram 106).dimension,
      HoloRowSound directData (106 : Fin 256) i := by
  exact Codes096Data.holo_rows_code106

theorem mixed_map_shape_code106 :
    directData.mixedMaps[106]!.representative < 5 ∧
    directData.mixedMaps[106]!.signs.size =
      directData.mixedMaps[106]!.pairNumbers.size ∧
    directData.mixedMaps[106]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 106).dimension := by
  exact Codes096Data.mixed_shape_code106

theorem mixed_rows_code106 :
    ∀ i : Fin ((mixedCoordinates directData).gram 106).dimension,
      MixedRowSound directData (106 : Fin 256) i := by
  exact Codes096Data.mixed_rows_code106

theorem holo_map_shape_code107 :
    directData.holoMaps[107]!.representative < 5 ∧
    directData.holoMaps[107]!.signs.size =
      directData.holoMaps[107]!.pairNumbers.size ∧
    directData.holoMaps[107]!.pairNumbers.size =
      ((holoCoordinates directData).gram 107).dimension := by
  exact Codes096Data.holo_shape_code107

theorem holo_rows_code107 :
    ∀ i : Fin ((holoCoordinates directData).gram 107).dimension,
      HoloRowSound directData (107 : Fin 256) i := by
  exact Codes096Data.holo_rows_code107

theorem mixed_map_shape_code107 :
    directData.mixedMaps[107]!.representative < 5 ∧
    directData.mixedMaps[107]!.signs.size =
      directData.mixedMaps[107]!.pairNumbers.size ∧
    directData.mixedMaps[107]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 107).dimension := by
  exact Codes096Data.mixed_shape_code107

theorem mixed_rows_code107 :
    ∀ i : Fin ((mixedCoordinates directData).gram 107).dimension,
      MixedRowSound directData (107 : Fin 256) i := by
  exact Codes096Data.mixed_rows_code107

theorem holo_map_shape_code108 :
    directData.holoMaps[108]!.representative < 5 ∧
    directData.holoMaps[108]!.signs.size =
      directData.holoMaps[108]!.pairNumbers.size ∧
    directData.holoMaps[108]!.pairNumbers.size =
      ((holoCoordinates directData).gram 108).dimension := by
  exact Codes096Data.holo_shape_code108

theorem holo_rows_code108 :
    ∀ i : Fin ((holoCoordinates directData).gram 108).dimension,
      HoloRowSound directData (108 : Fin 256) i := by
  exact Codes096Data.holo_rows_code108

theorem mixed_map_shape_code108 :
    directData.mixedMaps[108]!.representative < 5 ∧
    directData.mixedMaps[108]!.signs.size =
      directData.mixedMaps[108]!.pairNumbers.size ∧
    directData.mixedMaps[108]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 108).dimension := by
  exact Codes096Data.mixed_shape_code108

theorem mixed_rows_code108 :
    ∀ i : Fin ((mixedCoordinates directData).gram 108).dimension,
      MixedRowSound directData (108 : Fin 256) i := by
  exact Codes096Data.mixed_rows_code108

theorem holo_map_shape_code109 :
    directData.holoMaps[109]!.representative < 5 ∧
    directData.holoMaps[109]!.signs.size =
      directData.holoMaps[109]!.pairNumbers.size ∧
    directData.holoMaps[109]!.pairNumbers.size =
      ((holoCoordinates directData).gram 109).dimension := by
  exact Codes096Data.holo_shape_code109

theorem holo_rows_code109 :
    ∀ i : Fin ((holoCoordinates directData).gram 109).dimension,
      HoloRowSound directData (109 : Fin 256) i := by
  exact Codes096Data.holo_rows_code109

theorem mixed_map_shape_code109 :
    directData.mixedMaps[109]!.representative < 5 ∧
    directData.mixedMaps[109]!.signs.size =
      directData.mixedMaps[109]!.pairNumbers.size ∧
    directData.mixedMaps[109]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 109).dimension := by
  exact Codes096Data.mixed_shape_code109

theorem mixed_rows_code109 :
    ∀ i : Fin ((mixedCoordinates directData).gram 109).dimension,
      MixedRowSound directData (109 : Fin 256) i := by
  exact Codes096Data.mixed_rows_code109

theorem holo_map_shape_code110 :
    directData.holoMaps[110]!.representative < 5 ∧
    directData.holoMaps[110]!.signs.size =
      directData.holoMaps[110]!.pairNumbers.size ∧
    directData.holoMaps[110]!.pairNumbers.size =
      ((holoCoordinates directData).gram 110).dimension := by
  exact Codes096Data.holo_shape_code110

theorem holo_rows_code110 :
    ∀ i : Fin ((holoCoordinates directData).gram 110).dimension,
      HoloRowSound directData (110 : Fin 256) i := by
  exact Codes096Data.holo_rows_code110

theorem mixed_map_shape_code110 :
    directData.mixedMaps[110]!.representative < 5 ∧
    directData.mixedMaps[110]!.signs.size =
      directData.mixedMaps[110]!.pairNumbers.size ∧
    directData.mixedMaps[110]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 110).dimension := by
  exact Codes096Data.mixed_shape_code110

theorem mixed_rows_code110 :
    ∀ i : Fin ((mixedCoordinates directData).gram 110).dimension,
      MixedRowSound directData (110 : Fin 256) i := by
  exact Codes096Data.mixed_rows_code110

theorem holo_map_shape_code111 :
    directData.holoMaps[111]!.representative < 5 ∧
    directData.holoMaps[111]!.signs.size =
      directData.holoMaps[111]!.pairNumbers.size ∧
    directData.holoMaps[111]!.pairNumbers.size =
      ((holoCoordinates directData).gram 111).dimension := by
  exact Codes096Data.holo_shape_code111

theorem holo_rows_code111 :
    ∀ i : Fin ((holoCoordinates directData).gram 111).dimension,
      HoloRowSound directData (111 : Fin 256) i := by
  exact Codes096Data.holo_rows_code111

theorem mixed_map_shape_code111 :
    directData.mixedMaps[111]!.representative < 5 ∧
    directData.mixedMaps[111]!.signs.size =
      directData.mixedMaps[111]!.pairNumbers.size ∧
    directData.mixedMaps[111]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 111).dimension := by
  exact Codes096Data.mixed_shape_code111

theorem mixed_rows_code111 :
    ∀ i : Fin ((mixedCoordinates directData).gram 111).dimension,
      MixedRowSound directData (111 : Fin 256) i := by
  exact Codes096Data.mixed_rows_code111

end PauliDirectGramDraft.FiniteBlockCertificates
