/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code112 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112.holo_rows_code112
   digest: Exact holo_rows_code112 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.HoloCode112.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.MixedCode112.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.HoloCode113.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.MixedCode113.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.HoloCode114.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.MixedCode114.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.HoloCode115.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.MixedCode115.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.HoloCode116.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.MixedCode116.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.HoloCode117.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.MixedCode117.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.HoloCode118.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.MixedCode118.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.HoloCode119.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.MixedCode119.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.HoloCode120.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.MixedCode120.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.HoloCode121.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.MixedCode121.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.HoloCode122.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.MixedCode122.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.HoloCode123.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.MixedCode123.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.HoloCode124.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.MixedCode124.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.HoloCode125.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.MixedCode125.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.HoloCode126.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.MixedCode126.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.HoloCode127.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.MixedCode127.Rows000To005

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates

theorem holo_map_shape_code112 :
    directData.holoMaps[112]!.representative < 5 ∧
    directData.holoMaps[112]!.signs.size =
      directData.holoMaps[112]!.pairNumbers.size ∧
    directData.holoMaps[112]!.pairNumbers.size =
      ((holoCoordinates directData).gram 112).dimension := by
  exact Codes112Data.holo_shape_code112

theorem holo_rows_code112 :
    ∀ i : Fin ((holoCoordinates directData).gram 112).dimension,
      HoloRowSound directData (112 : Fin 256) i := by
  exact Codes112Data.holo_rows_code112

theorem mixed_map_shape_code112 :
    directData.mixedMaps[112]!.representative < 5 ∧
    directData.mixedMaps[112]!.signs.size =
      directData.mixedMaps[112]!.pairNumbers.size ∧
    directData.mixedMaps[112]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 112).dimension := by
  exact Codes112Data.mixed_shape_code112

theorem mixed_rows_code112 :
    ∀ i : Fin ((mixedCoordinates directData).gram 112).dimension,
      MixedRowSound directData (112 : Fin 256) i := by
  exact Codes112Data.mixed_rows_code112

theorem holo_map_shape_code113 :
    directData.holoMaps[113]!.representative < 5 ∧
    directData.holoMaps[113]!.signs.size =
      directData.holoMaps[113]!.pairNumbers.size ∧
    directData.holoMaps[113]!.pairNumbers.size =
      ((holoCoordinates directData).gram 113).dimension := by
  exact Codes112Data.holo_shape_code113

theorem holo_rows_code113 :
    ∀ i : Fin ((holoCoordinates directData).gram 113).dimension,
      HoloRowSound directData (113 : Fin 256) i := by
  exact Codes112Data.holo_rows_code113

theorem mixed_map_shape_code113 :
    directData.mixedMaps[113]!.representative < 5 ∧
    directData.mixedMaps[113]!.signs.size =
      directData.mixedMaps[113]!.pairNumbers.size ∧
    directData.mixedMaps[113]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 113).dimension := by
  exact Codes112Data.mixed_shape_code113

theorem mixed_rows_code113 :
    ∀ i : Fin ((mixedCoordinates directData).gram 113).dimension,
      MixedRowSound directData (113 : Fin 256) i := by
  exact Codes112Data.mixed_rows_code113

theorem holo_map_shape_code114 :
    directData.holoMaps[114]!.representative < 5 ∧
    directData.holoMaps[114]!.signs.size =
      directData.holoMaps[114]!.pairNumbers.size ∧
    directData.holoMaps[114]!.pairNumbers.size =
      ((holoCoordinates directData).gram 114).dimension := by
  exact Codes112Data.holo_shape_code114

theorem holo_rows_code114 :
    ∀ i : Fin ((holoCoordinates directData).gram 114).dimension,
      HoloRowSound directData (114 : Fin 256) i := by
  exact Codes112Data.holo_rows_code114

theorem mixed_map_shape_code114 :
    directData.mixedMaps[114]!.representative < 5 ∧
    directData.mixedMaps[114]!.signs.size =
      directData.mixedMaps[114]!.pairNumbers.size ∧
    directData.mixedMaps[114]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 114).dimension := by
  exact Codes112Data.mixed_shape_code114

theorem mixed_rows_code114 :
    ∀ i : Fin ((mixedCoordinates directData).gram 114).dimension,
      MixedRowSound directData (114 : Fin 256) i := by
  exact Codes112Data.mixed_rows_code114

theorem holo_map_shape_code115 :
    directData.holoMaps[115]!.representative < 5 ∧
    directData.holoMaps[115]!.signs.size =
      directData.holoMaps[115]!.pairNumbers.size ∧
    directData.holoMaps[115]!.pairNumbers.size =
      ((holoCoordinates directData).gram 115).dimension := by
  exact Codes112Data.holo_shape_code115

theorem holo_rows_code115 :
    ∀ i : Fin ((holoCoordinates directData).gram 115).dimension,
      HoloRowSound directData (115 : Fin 256) i := by
  exact Codes112Data.holo_rows_code115

theorem mixed_map_shape_code115 :
    directData.mixedMaps[115]!.representative < 5 ∧
    directData.mixedMaps[115]!.signs.size =
      directData.mixedMaps[115]!.pairNumbers.size ∧
    directData.mixedMaps[115]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 115).dimension := by
  exact Codes112Data.mixed_shape_code115

theorem mixed_rows_code115 :
    ∀ i : Fin ((mixedCoordinates directData).gram 115).dimension,
      MixedRowSound directData (115 : Fin 256) i := by
  exact Codes112Data.mixed_rows_code115

theorem holo_map_shape_code116 :
    directData.holoMaps[116]!.representative < 5 ∧
    directData.holoMaps[116]!.signs.size =
      directData.holoMaps[116]!.pairNumbers.size ∧
    directData.holoMaps[116]!.pairNumbers.size =
      ((holoCoordinates directData).gram 116).dimension := by
  exact Codes112Data.holo_shape_code116

theorem holo_rows_code116 :
    ∀ i : Fin ((holoCoordinates directData).gram 116).dimension,
      HoloRowSound directData (116 : Fin 256) i := by
  exact Codes112Data.holo_rows_code116

theorem mixed_map_shape_code116 :
    directData.mixedMaps[116]!.representative < 5 ∧
    directData.mixedMaps[116]!.signs.size =
      directData.mixedMaps[116]!.pairNumbers.size ∧
    directData.mixedMaps[116]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 116).dimension := by
  exact Codes112Data.mixed_shape_code116

theorem mixed_rows_code116 :
    ∀ i : Fin ((mixedCoordinates directData).gram 116).dimension,
      MixedRowSound directData (116 : Fin 256) i := by
  exact Codes112Data.mixed_rows_code116

theorem holo_map_shape_code117 :
    directData.holoMaps[117]!.representative < 5 ∧
    directData.holoMaps[117]!.signs.size =
      directData.holoMaps[117]!.pairNumbers.size ∧
    directData.holoMaps[117]!.pairNumbers.size =
      ((holoCoordinates directData).gram 117).dimension := by
  exact Codes112Data.holo_shape_code117

theorem holo_rows_code117 :
    ∀ i : Fin ((holoCoordinates directData).gram 117).dimension,
      HoloRowSound directData (117 : Fin 256) i := by
  exact Codes112Data.holo_rows_code117

theorem mixed_map_shape_code117 :
    directData.mixedMaps[117]!.representative < 5 ∧
    directData.mixedMaps[117]!.signs.size =
      directData.mixedMaps[117]!.pairNumbers.size ∧
    directData.mixedMaps[117]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 117).dimension := by
  exact Codes112Data.mixed_shape_code117

theorem mixed_rows_code117 :
    ∀ i : Fin ((mixedCoordinates directData).gram 117).dimension,
      MixedRowSound directData (117 : Fin 256) i := by
  exact Codes112Data.mixed_rows_code117

theorem holo_map_shape_code118 :
    directData.holoMaps[118]!.representative < 5 ∧
    directData.holoMaps[118]!.signs.size =
      directData.holoMaps[118]!.pairNumbers.size ∧
    directData.holoMaps[118]!.pairNumbers.size =
      ((holoCoordinates directData).gram 118).dimension := by
  exact Codes112Data.holo_shape_code118

theorem holo_rows_code118 :
    ∀ i : Fin ((holoCoordinates directData).gram 118).dimension,
      HoloRowSound directData (118 : Fin 256) i := by
  exact Codes112Data.holo_rows_code118

theorem mixed_map_shape_code118 :
    directData.mixedMaps[118]!.representative < 5 ∧
    directData.mixedMaps[118]!.signs.size =
      directData.mixedMaps[118]!.pairNumbers.size ∧
    directData.mixedMaps[118]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 118).dimension := by
  exact Codes112Data.mixed_shape_code118

theorem mixed_rows_code118 :
    ∀ i : Fin ((mixedCoordinates directData).gram 118).dimension,
      MixedRowSound directData (118 : Fin 256) i := by
  exact Codes112Data.mixed_rows_code118

theorem holo_map_shape_code119 :
    directData.holoMaps[119]!.representative < 5 ∧
    directData.holoMaps[119]!.signs.size =
      directData.holoMaps[119]!.pairNumbers.size ∧
    directData.holoMaps[119]!.pairNumbers.size =
      ((holoCoordinates directData).gram 119).dimension := by
  exact Codes112Data.holo_shape_code119

theorem holo_rows_code119 :
    ∀ i : Fin ((holoCoordinates directData).gram 119).dimension,
      HoloRowSound directData (119 : Fin 256) i := by
  exact Codes112Data.holo_rows_code119

theorem mixed_map_shape_code119 :
    directData.mixedMaps[119]!.representative < 5 ∧
    directData.mixedMaps[119]!.signs.size =
      directData.mixedMaps[119]!.pairNumbers.size ∧
    directData.mixedMaps[119]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 119).dimension := by
  exact Codes112Data.mixed_shape_code119

theorem mixed_rows_code119 :
    ∀ i : Fin ((mixedCoordinates directData).gram 119).dimension,
      MixedRowSound directData (119 : Fin 256) i := by
  exact Codes112Data.mixed_rows_code119

theorem holo_map_shape_code120 :
    directData.holoMaps[120]!.representative < 5 ∧
    directData.holoMaps[120]!.signs.size =
      directData.holoMaps[120]!.pairNumbers.size ∧
    directData.holoMaps[120]!.pairNumbers.size =
      ((holoCoordinates directData).gram 120).dimension := by
  exact Codes112Data.holo_shape_code120

theorem holo_rows_code120 :
    ∀ i : Fin ((holoCoordinates directData).gram 120).dimension,
      HoloRowSound directData (120 : Fin 256) i := by
  exact Codes112Data.holo_rows_code120

theorem mixed_map_shape_code120 :
    directData.mixedMaps[120]!.representative < 5 ∧
    directData.mixedMaps[120]!.signs.size =
      directData.mixedMaps[120]!.pairNumbers.size ∧
    directData.mixedMaps[120]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 120).dimension := by
  exact Codes112Data.mixed_shape_code120

theorem mixed_rows_code120 :
    ∀ i : Fin ((mixedCoordinates directData).gram 120).dimension,
      MixedRowSound directData (120 : Fin 256) i := by
  exact Codes112Data.mixed_rows_code120

theorem holo_map_shape_code121 :
    directData.holoMaps[121]!.representative < 5 ∧
    directData.holoMaps[121]!.signs.size =
      directData.holoMaps[121]!.pairNumbers.size ∧
    directData.holoMaps[121]!.pairNumbers.size =
      ((holoCoordinates directData).gram 121).dimension := by
  exact Codes112Data.holo_shape_code121

theorem holo_rows_code121 :
    ∀ i : Fin ((holoCoordinates directData).gram 121).dimension,
      HoloRowSound directData (121 : Fin 256) i := by
  exact Codes112Data.holo_rows_code121

theorem mixed_map_shape_code121 :
    directData.mixedMaps[121]!.representative < 5 ∧
    directData.mixedMaps[121]!.signs.size =
      directData.mixedMaps[121]!.pairNumbers.size ∧
    directData.mixedMaps[121]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 121).dimension := by
  exact Codes112Data.mixed_shape_code121

theorem mixed_rows_code121 :
    ∀ i : Fin ((mixedCoordinates directData).gram 121).dimension,
      MixedRowSound directData (121 : Fin 256) i := by
  exact Codes112Data.mixed_rows_code121

theorem holo_map_shape_code122 :
    directData.holoMaps[122]!.representative < 5 ∧
    directData.holoMaps[122]!.signs.size =
      directData.holoMaps[122]!.pairNumbers.size ∧
    directData.holoMaps[122]!.pairNumbers.size =
      ((holoCoordinates directData).gram 122).dimension := by
  exact Codes112Data.holo_shape_code122

theorem holo_rows_code122 :
    ∀ i : Fin ((holoCoordinates directData).gram 122).dimension,
      HoloRowSound directData (122 : Fin 256) i := by
  exact Codes112Data.holo_rows_code122

theorem mixed_map_shape_code122 :
    directData.mixedMaps[122]!.representative < 5 ∧
    directData.mixedMaps[122]!.signs.size =
      directData.mixedMaps[122]!.pairNumbers.size ∧
    directData.mixedMaps[122]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 122).dimension := by
  exact Codes112Data.mixed_shape_code122

theorem mixed_rows_code122 :
    ∀ i : Fin ((mixedCoordinates directData).gram 122).dimension,
      MixedRowSound directData (122 : Fin 256) i := by
  exact Codes112Data.mixed_rows_code122

theorem holo_map_shape_code123 :
    directData.holoMaps[123]!.representative < 5 ∧
    directData.holoMaps[123]!.signs.size =
      directData.holoMaps[123]!.pairNumbers.size ∧
    directData.holoMaps[123]!.pairNumbers.size =
      ((holoCoordinates directData).gram 123).dimension := by
  exact Codes112Data.holo_shape_code123

theorem holo_rows_code123 :
    ∀ i : Fin ((holoCoordinates directData).gram 123).dimension,
      HoloRowSound directData (123 : Fin 256) i := by
  exact Codes112Data.holo_rows_code123

theorem mixed_map_shape_code123 :
    directData.mixedMaps[123]!.representative < 5 ∧
    directData.mixedMaps[123]!.signs.size =
      directData.mixedMaps[123]!.pairNumbers.size ∧
    directData.mixedMaps[123]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 123).dimension := by
  exact Codes112Data.mixed_shape_code123

theorem mixed_rows_code123 :
    ∀ i : Fin ((mixedCoordinates directData).gram 123).dimension,
      MixedRowSound directData (123 : Fin 256) i := by
  exact Codes112Data.mixed_rows_code123

theorem holo_map_shape_code124 :
    directData.holoMaps[124]!.representative < 5 ∧
    directData.holoMaps[124]!.signs.size =
      directData.holoMaps[124]!.pairNumbers.size ∧
    directData.holoMaps[124]!.pairNumbers.size =
      ((holoCoordinates directData).gram 124).dimension := by
  exact Codes112Data.holo_shape_code124

theorem holo_rows_code124 :
    ∀ i : Fin ((holoCoordinates directData).gram 124).dimension,
      HoloRowSound directData (124 : Fin 256) i := by
  exact Codes112Data.holo_rows_code124

theorem mixed_map_shape_code124 :
    directData.mixedMaps[124]!.representative < 5 ∧
    directData.mixedMaps[124]!.signs.size =
      directData.mixedMaps[124]!.pairNumbers.size ∧
    directData.mixedMaps[124]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 124).dimension := by
  exact Codes112Data.mixed_shape_code124

theorem mixed_rows_code124 :
    ∀ i : Fin ((mixedCoordinates directData).gram 124).dimension,
      MixedRowSound directData (124 : Fin 256) i := by
  exact Codes112Data.mixed_rows_code124

theorem holo_map_shape_code125 :
    directData.holoMaps[125]!.representative < 5 ∧
    directData.holoMaps[125]!.signs.size =
      directData.holoMaps[125]!.pairNumbers.size ∧
    directData.holoMaps[125]!.pairNumbers.size =
      ((holoCoordinates directData).gram 125).dimension := by
  exact Codes112Data.holo_shape_code125

theorem holo_rows_code125 :
    ∀ i : Fin ((holoCoordinates directData).gram 125).dimension,
      HoloRowSound directData (125 : Fin 256) i := by
  exact Codes112Data.holo_rows_code125

theorem mixed_map_shape_code125 :
    directData.mixedMaps[125]!.representative < 5 ∧
    directData.mixedMaps[125]!.signs.size =
      directData.mixedMaps[125]!.pairNumbers.size ∧
    directData.mixedMaps[125]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 125).dimension := by
  exact Codes112Data.mixed_shape_code125

theorem mixed_rows_code125 :
    ∀ i : Fin ((mixedCoordinates directData).gram 125).dimension,
      MixedRowSound directData (125 : Fin 256) i := by
  exact Codes112Data.mixed_rows_code125

theorem holo_map_shape_code126 :
    directData.holoMaps[126]!.representative < 5 ∧
    directData.holoMaps[126]!.signs.size =
      directData.holoMaps[126]!.pairNumbers.size ∧
    directData.holoMaps[126]!.pairNumbers.size =
      ((holoCoordinates directData).gram 126).dimension := by
  exact Codes112Data.holo_shape_code126

theorem holo_rows_code126 :
    ∀ i : Fin ((holoCoordinates directData).gram 126).dimension,
      HoloRowSound directData (126 : Fin 256) i := by
  exact Codes112Data.holo_rows_code126

theorem mixed_map_shape_code126 :
    directData.mixedMaps[126]!.representative < 5 ∧
    directData.mixedMaps[126]!.signs.size =
      directData.mixedMaps[126]!.pairNumbers.size ∧
    directData.mixedMaps[126]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 126).dimension := by
  exact Codes112Data.mixed_shape_code126

theorem mixed_rows_code126 :
    ∀ i : Fin ((mixedCoordinates directData).gram 126).dimension,
      MixedRowSound directData (126 : Fin 256) i := by
  exact Codes112Data.mixed_rows_code126

theorem holo_map_shape_code127 :
    directData.holoMaps[127]!.representative < 5 ∧
    directData.holoMaps[127]!.signs.size =
      directData.holoMaps[127]!.pairNumbers.size ∧
    directData.holoMaps[127]!.pairNumbers.size =
      ((holoCoordinates directData).gram 127).dimension := by
  exact Codes112Data.holo_shape_code127

theorem holo_rows_code127 :
    ∀ i : Fin ((holoCoordinates directData).gram 127).dimension,
      HoloRowSound directData (127 : Fin 256) i := by
  exact Codes112Data.holo_rows_code127

theorem mixed_map_shape_code127 :
    directData.mixedMaps[127]!.representative < 5 ∧
    directData.mixedMaps[127]!.signs.size =
      directData.mixedMaps[127]!.pairNumbers.size ∧
    directData.mixedMaps[127]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 127).dimension := by
  exact Codes112Data.mixed_shape_code127

theorem mixed_rows_code127 :
    ∀ i : Fin ((mixedCoordinates directData).gram 127).dimension,
      MixedRowSound directData (127 : Fin 256) i := by
  exact Codes112Data.mixed_rows_code127

end PauliDirectGramDraft.FiniteBlockCertificates
