/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code128 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128.holo_rows_code128
   digest: Exact holo_rows_code128 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.HoloCode128.Rows000To019
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.MixedCode128.Rows000To039
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.HoloCode129.Rows000To013
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.MixedCode129.Rows000To027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.HoloCode130.Rows000To013
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.MixedCode130.Rows000To027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.HoloCode131.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.MixedCode131.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.HoloCode132.Rows000To013
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.MixedCode132.Rows000To027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.HoloCode133.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.MixedCode133.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.HoloCode134.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.MixedCode134.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.HoloCode135.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.MixedCode135.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.HoloCode136.Rows000To019
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.MixedCode136.Rows000To039
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.HoloCode137.Rows000To013
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.MixedCode137.Rows000To027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.HoloCode138.Rows000To013
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.MixedCode138.Rows000To027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.HoloCode139.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.MixedCode139.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.HoloCode140.Rows000To013
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.MixedCode140.Rows000To027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.HoloCode141.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.MixedCode141.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.HoloCode142.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.MixedCode142.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.HoloCode143.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.MixedCode143.Rows000To005

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates

theorem holo_map_shape_code128 :
    directData.holoMaps[128]!.representative < 5 ∧
    directData.holoMaps[128]!.signs.size =
      directData.holoMaps[128]!.pairNumbers.size ∧
    directData.holoMaps[128]!.pairNumbers.size =
      ((holoCoordinates directData).gram 128).dimension := by
  exact Codes128Data.holo_shape_code128

theorem holo_rows_code128 :
    ∀ i : Fin ((holoCoordinates directData).gram 128).dimension,
      HoloRowSound directData (128 : Fin 256) i := by
  exact Codes128Data.holo_rows_code128

theorem mixed_map_shape_code128 :
    directData.mixedMaps[128]!.representative < 5 ∧
    directData.mixedMaps[128]!.signs.size =
      directData.mixedMaps[128]!.pairNumbers.size ∧
    directData.mixedMaps[128]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 128).dimension := by
  exact Codes128Data.mixed_shape_code128

theorem mixed_rows_code128 :
    ∀ i : Fin ((mixedCoordinates directData).gram 128).dimension,
      MixedRowSound directData (128 : Fin 256) i := by
  exact Codes128Data.mixed_rows_code128

theorem holo_map_shape_code129 :
    directData.holoMaps[129]!.representative < 5 ∧
    directData.holoMaps[129]!.signs.size =
      directData.holoMaps[129]!.pairNumbers.size ∧
    directData.holoMaps[129]!.pairNumbers.size =
      ((holoCoordinates directData).gram 129).dimension := by
  exact Codes128Data.holo_shape_code129

theorem holo_rows_code129 :
    ∀ i : Fin ((holoCoordinates directData).gram 129).dimension,
      HoloRowSound directData (129 : Fin 256) i := by
  exact Codes128Data.holo_rows_code129

theorem mixed_map_shape_code129 :
    directData.mixedMaps[129]!.representative < 5 ∧
    directData.mixedMaps[129]!.signs.size =
      directData.mixedMaps[129]!.pairNumbers.size ∧
    directData.mixedMaps[129]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 129).dimension := by
  exact Codes128Data.mixed_shape_code129

theorem mixed_rows_code129 :
    ∀ i : Fin ((mixedCoordinates directData).gram 129).dimension,
      MixedRowSound directData (129 : Fin 256) i := by
  exact Codes128Data.mixed_rows_code129

theorem holo_map_shape_code130 :
    directData.holoMaps[130]!.representative < 5 ∧
    directData.holoMaps[130]!.signs.size =
      directData.holoMaps[130]!.pairNumbers.size ∧
    directData.holoMaps[130]!.pairNumbers.size =
      ((holoCoordinates directData).gram 130).dimension := by
  exact Codes128Data.holo_shape_code130

theorem holo_rows_code130 :
    ∀ i : Fin ((holoCoordinates directData).gram 130).dimension,
      HoloRowSound directData (130 : Fin 256) i := by
  exact Codes128Data.holo_rows_code130

theorem mixed_map_shape_code130 :
    directData.mixedMaps[130]!.representative < 5 ∧
    directData.mixedMaps[130]!.signs.size =
      directData.mixedMaps[130]!.pairNumbers.size ∧
    directData.mixedMaps[130]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 130).dimension := by
  exact Codes128Data.mixed_shape_code130

theorem mixed_rows_code130 :
    ∀ i : Fin ((mixedCoordinates directData).gram 130).dimension,
      MixedRowSound directData (130 : Fin 256) i := by
  exact Codes128Data.mixed_rows_code130

theorem holo_map_shape_code131 :
    directData.holoMaps[131]!.representative < 5 ∧
    directData.holoMaps[131]!.signs.size =
      directData.holoMaps[131]!.pairNumbers.size ∧
    directData.holoMaps[131]!.pairNumbers.size =
      ((holoCoordinates directData).gram 131).dimension := by
  exact Codes128Data.holo_shape_code131

theorem holo_rows_code131 :
    ∀ i : Fin ((holoCoordinates directData).gram 131).dimension,
      HoloRowSound directData (131 : Fin 256) i := by
  exact Codes128Data.holo_rows_code131

theorem mixed_map_shape_code131 :
    directData.mixedMaps[131]!.representative < 5 ∧
    directData.mixedMaps[131]!.signs.size =
      directData.mixedMaps[131]!.pairNumbers.size ∧
    directData.mixedMaps[131]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 131).dimension := by
  exact Codes128Data.mixed_shape_code131

theorem mixed_rows_code131 :
    ∀ i : Fin ((mixedCoordinates directData).gram 131).dimension,
      MixedRowSound directData (131 : Fin 256) i := by
  exact Codes128Data.mixed_rows_code131

theorem holo_map_shape_code132 :
    directData.holoMaps[132]!.representative < 5 ∧
    directData.holoMaps[132]!.signs.size =
      directData.holoMaps[132]!.pairNumbers.size ∧
    directData.holoMaps[132]!.pairNumbers.size =
      ((holoCoordinates directData).gram 132).dimension := by
  exact Codes128Data.holo_shape_code132

theorem holo_rows_code132 :
    ∀ i : Fin ((holoCoordinates directData).gram 132).dimension,
      HoloRowSound directData (132 : Fin 256) i := by
  exact Codes128Data.holo_rows_code132

theorem mixed_map_shape_code132 :
    directData.mixedMaps[132]!.representative < 5 ∧
    directData.mixedMaps[132]!.signs.size =
      directData.mixedMaps[132]!.pairNumbers.size ∧
    directData.mixedMaps[132]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 132).dimension := by
  exact Codes128Data.mixed_shape_code132

theorem mixed_rows_code132 :
    ∀ i : Fin ((mixedCoordinates directData).gram 132).dimension,
      MixedRowSound directData (132 : Fin 256) i := by
  exact Codes128Data.mixed_rows_code132

theorem holo_map_shape_code133 :
    directData.holoMaps[133]!.representative < 5 ∧
    directData.holoMaps[133]!.signs.size =
      directData.holoMaps[133]!.pairNumbers.size ∧
    directData.holoMaps[133]!.pairNumbers.size =
      ((holoCoordinates directData).gram 133).dimension := by
  exact Codes128Data.holo_shape_code133

theorem holo_rows_code133 :
    ∀ i : Fin ((holoCoordinates directData).gram 133).dimension,
      HoloRowSound directData (133 : Fin 256) i := by
  exact Codes128Data.holo_rows_code133

theorem mixed_map_shape_code133 :
    directData.mixedMaps[133]!.representative < 5 ∧
    directData.mixedMaps[133]!.signs.size =
      directData.mixedMaps[133]!.pairNumbers.size ∧
    directData.mixedMaps[133]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 133).dimension := by
  exact Codes128Data.mixed_shape_code133

theorem mixed_rows_code133 :
    ∀ i : Fin ((mixedCoordinates directData).gram 133).dimension,
      MixedRowSound directData (133 : Fin 256) i := by
  exact Codes128Data.mixed_rows_code133

theorem holo_map_shape_code134 :
    directData.holoMaps[134]!.representative < 5 ∧
    directData.holoMaps[134]!.signs.size =
      directData.holoMaps[134]!.pairNumbers.size ∧
    directData.holoMaps[134]!.pairNumbers.size =
      ((holoCoordinates directData).gram 134).dimension := by
  exact Codes128Data.holo_shape_code134

theorem holo_rows_code134 :
    ∀ i : Fin ((holoCoordinates directData).gram 134).dimension,
      HoloRowSound directData (134 : Fin 256) i := by
  exact Codes128Data.holo_rows_code134

theorem mixed_map_shape_code134 :
    directData.mixedMaps[134]!.representative < 5 ∧
    directData.mixedMaps[134]!.signs.size =
      directData.mixedMaps[134]!.pairNumbers.size ∧
    directData.mixedMaps[134]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 134).dimension := by
  exact Codes128Data.mixed_shape_code134

theorem mixed_rows_code134 :
    ∀ i : Fin ((mixedCoordinates directData).gram 134).dimension,
      MixedRowSound directData (134 : Fin 256) i := by
  exact Codes128Data.mixed_rows_code134

theorem holo_map_shape_code135 :
    directData.holoMaps[135]!.representative < 5 ∧
    directData.holoMaps[135]!.signs.size =
      directData.holoMaps[135]!.pairNumbers.size ∧
    directData.holoMaps[135]!.pairNumbers.size =
      ((holoCoordinates directData).gram 135).dimension := by
  exact Codes128Data.holo_shape_code135

theorem holo_rows_code135 :
    ∀ i : Fin ((holoCoordinates directData).gram 135).dimension,
      HoloRowSound directData (135 : Fin 256) i := by
  exact Codes128Data.holo_rows_code135

theorem mixed_map_shape_code135 :
    directData.mixedMaps[135]!.representative < 5 ∧
    directData.mixedMaps[135]!.signs.size =
      directData.mixedMaps[135]!.pairNumbers.size ∧
    directData.mixedMaps[135]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 135).dimension := by
  exact Codes128Data.mixed_shape_code135

theorem mixed_rows_code135 :
    ∀ i : Fin ((mixedCoordinates directData).gram 135).dimension,
      MixedRowSound directData (135 : Fin 256) i := by
  exact Codes128Data.mixed_rows_code135

theorem holo_map_shape_code136 :
    directData.holoMaps[136]!.representative < 5 ∧
    directData.holoMaps[136]!.signs.size =
      directData.holoMaps[136]!.pairNumbers.size ∧
    directData.holoMaps[136]!.pairNumbers.size =
      ((holoCoordinates directData).gram 136).dimension := by
  exact Codes128Data.holo_shape_code136

theorem holo_rows_code136 :
    ∀ i : Fin ((holoCoordinates directData).gram 136).dimension,
      HoloRowSound directData (136 : Fin 256) i := by
  exact Codes128Data.holo_rows_code136

theorem mixed_map_shape_code136 :
    directData.mixedMaps[136]!.representative < 5 ∧
    directData.mixedMaps[136]!.signs.size =
      directData.mixedMaps[136]!.pairNumbers.size ∧
    directData.mixedMaps[136]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 136).dimension := by
  exact Codes128Data.mixed_shape_code136

theorem mixed_rows_code136 :
    ∀ i : Fin ((mixedCoordinates directData).gram 136).dimension,
      MixedRowSound directData (136 : Fin 256) i := by
  exact Codes128Data.mixed_rows_code136

theorem holo_map_shape_code137 :
    directData.holoMaps[137]!.representative < 5 ∧
    directData.holoMaps[137]!.signs.size =
      directData.holoMaps[137]!.pairNumbers.size ∧
    directData.holoMaps[137]!.pairNumbers.size =
      ((holoCoordinates directData).gram 137).dimension := by
  exact Codes128Data.holo_shape_code137

theorem holo_rows_code137 :
    ∀ i : Fin ((holoCoordinates directData).gram 137).dimension,
      HoloRowSound directData (137 : Fin 256) i := by
  exact Codes128Data.holo_rows_code137

theorem mixed_map_shape_code137 :
    directData.mixedMaps[137]!.representative < 5 ∧
    directData.mixedMaps[137]!.signs.size =
      directData.mixedMaps[137]!.pairNumbers.size ∧
    directData.mixedMaps[137]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 137).dimension := by
  exact Codes128Data.mixed_shape_code137

theorem mixed_rows_code137 :
    ∀ i : Fin ((mixedCoordinates directData).gram 137).dimension,
      MixedRowSound directData (137 : Fin 256) i := by
  exact Codes128Data.mixed_rows_code137

theorem holo_map_shape_code138 :
    directData.holoMaps[138]!.representative < 5 ∧
    directData.holoMaps[138]!.signs.size =
      directData.holoMaps[138]!.pairNumbers.size ∧
    directData.holoMaps[138]!.pairNumbers.size =
      ((holoCoordinates directData).gram 138).dimension := by
  exact Codes128Data.holo_shape_code138

theorem holo_rows_code138 :
    ∀ i : Fin ((holoCoordinates directData).gram 138).dimension,
      HoloRowSound directData (138 : Fin 256) i := by
  exact Codes128Data.holo_rows_code138

theorem mixed_map_shape_code138 :
    directData.mixedMaps[138]!.representative < 5 ∧
    directData.mixedMaps[138]!.signs.size =
      directData.mixedMaps[138]!.pairNumbers.size ∧
    directData.mixedMaps[138]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 138).dimension := by
  exact Codes128Data.mixed_shape_code138

theorem mixed_rows_code138 :
    ∀ i : Fin ((mixedCoordinates directData).gram 138).dimension,
      MixedRowSound directData (138 : Fin 256) i := by
  exact Codes128Data.mixed_rows_code138

theorem holo_map_shape_code139 :
    directData.holoMaps[139]!.representative < 5 ∧
    directData.holoMaps[139]!.signs.size =
      directData.holoMaps[139]!.pairNumbers.size ∧
    directData.holoMaps[139]!.pairNumbers.size =
      ((holoCoordinates directData).gram 139).dimension := by
  exact Codes128Data.holo_shape_code139

theorem holo_rows_code139 :
    ∀ i : Fin ((holoCoordinates directData).gram 139).dimension,
      HoloRowSound directData (139 : Fin 256) i := by
  exact Codes128Data.holo_rows_code139

theorem mixed_map_shape_code139 :
    directData.mixedMaps[139]!.representative < 5 ∧
    directData.mixedMaps[139]!.signs.size =
      directData.mixedMaps[139]!.pairNumbers.size ∧
    directData.mixedMaps[139]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 139).dimension := by
  exact Codes128Data.mixed_shape_code139

theorem mixed_rows_code139 :
    ∀ i : Fin ((mixedCoordinates directData).gram 139).dimension,
      MixedRowSound directData (139 : Fin 256) i := by
  exact Codes128Data.mixed_rows_code139

theorem holo_map_shape_code140 :
    directData.holoMaps[140]!.representative < 5 ∧
    directData.holoMaps[140]!.signs.size =
      directData.holoMaps[140]!.pairNumbers.size ∧
    directData.holoMaps[140]!.pairNumbers.size =
      ((holoCoordinates directData).gram 140).dimension := by
  exact Codes128Data.holo_shape_code140

theorem holo_rows_code140 :
    ∀ i : Fin ((holoCoordinates directData).gram 140).dimension,
      HoloRowSound directData (140 : Fin 256) i := by
  exact Codes128Data.holo_rows_code140

theorem mixed_map_shape_code140 :
    directData.mixedMaps[140]!.representative < 5 ∧
    directData.mixedMaps[140]!.signs.size =
      directData.mixedMaps[140]!.pairNumbers.size ∧
    directData.mixedMaps[140]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 140).dimension := by
  exact Codes128Data.mixed_shape_code140

theorem mixed_rows_code140 :
    ∀ i : Fin ((mixedCoordinates directData).gram 140).dimension,
      MixedRowSound directData (140 : Fin 256) i := by
  exact Codes128Data.mixed_rows_code140

theorem holo_map_shape_code141 :
    directData.holoMaps[141]!.representative < 5 ∧
    directData.holoMaps[141]!.signs.size =
      directData.holoMaps[141]!.pairNumbers.size ∧
    directData.holoMaps[141]!.pairNumbers.size =
      ((holoCoordinates directData).gram 141).dimension := by
  exact Codes128Data.holo_shape_code141

theorem holo_rows_code141 :
    ∀ i : Fin ((holoCoordinates directData).gram 141).dimension,
      HoloRowSound directData (141 : Fin 256) i := by
  exact Codes128Data.holo_rows_code141

theorem mixed_map_shape_code141 :
    directData.mixedMaps[141]!.representative < 5 ∧
    directData.mixedMaps[141]!.signs.size =
      directData.mixedMaps[141]!.pairNumbers.size ∧
    directData.mixedMaps[141]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 141).dimension := by
  exact Codes128Data.mixed_shape_code141

theorem mixed_rows_code141 :
    ∀ i : Fin ((mixedCoordinates directData).gram 141).dimension,
      MixedRowSound directData (141 : Fin 256) i := by
  exact Codes128Data.mixed_rows_code141

theorem holo_map_shape_code142 :
    directData.holoMaps[142]!.representative < 5 ∧
    directData.holoMaps[142]!.signs.size =
      directData.holoMaps[142]!.pairNumbers.size ∧
    directData.holoMaps[142]!.pairNumbers.size =
      ((holoCoordinates directData).gram 142).dimension := by
  exact Codes128Data.holo_shape_code142

theorem holo_rows_code142 :
    ∀ i : Fin ((holoCoordinates directData).gram 142).dimension,
      HoloRowSound directData (142 : Fin 256) i := by
  exact Codes128Data.holo_rows_code142

theorem mixed_map_shape_code142 :
    directData.mixedMaps[142]!.representative < 5 ∧
    directData.mixedMaps[142]!.signs.size =
      directData.mixedMaps[142]!.pairNumbers.size ∧
    directData.mixedMaps[142]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 142).dimension := by
  exact Codes128Data.mixed_shape_code142

theorem mixed_rows_code142 :
    ∀ i : Fin ((mixedCoordinates directData).gram 142).dimension,
      MixedRowSound directData (142 : Fin 256) i := by
  exact Codes128Data.mixed_rows_code142

theorem holo_map_shape_code143 :
    directData.holoMaps[143]!.representative < 5 ∧
    directData.holoMaps[143]!.signs.size =
      directData.holoMaps[143]!.pairNumbers.size ∧
    directData.holoMaps[143]!.pairNumbers.size =
      ((holoCoordinates directData).gram 143).dimension := by
  exact Codes128Data.holo_shape_code143

theorem holo_rows_code143 :
    ∀ i : Fin ((holoCoordinates directData).gram 143).dimension,
      HoloRowSound directData (143 : Fin 256) i := by
  exact Codes128Data.holo_rows_code143

theorem mixed_map_shape_code143 :
    directData.mixedMaps[143]!.representative < 5 ∧
    directData.mixedMaps[143]!.signs.size =
      directData.mixedMaps[143]!.pairNumbers.size ∧
    directData.mixedMaps[143]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 143).dimension := by
  exact Codes128Data.mixed_shape_code143

theorem mixed_rows_code143 :
    ∀ i : Fin ((mixedCoordinates directData).gram 143).dimension,
      MixedRowSound directData (143 : Fin 256) i := by
  exact Codes128Data.mixed_rows_code143

end PauliDirectGramDraft.FiniteBlockCertificates
