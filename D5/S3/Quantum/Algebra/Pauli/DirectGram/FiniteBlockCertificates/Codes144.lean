/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code144 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144.holo_rows_code144
   digest: Exact holo_rows_code144 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.HoloCode144.Rows000To013
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.MixedCode144.Rows000To027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.HoloCode145.Rows000To013
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.MixedCode145.Rows000To027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.HoloCode146.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.MixedCode146.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.HoloCode147.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.MixedCode147.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.HoloCode148.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.MixedCode148.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.HoloCode149.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.MixedCode149.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.HoloCode150.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.MixedCode150.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.HoloCode151.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.MixedCode151.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.HoloCode152.Rows000To013
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.MixedCode152.Rows000To027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.HoloCode153.Rows000To013
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.MixedCode153.Rows000To027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.HoloCode154.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.MixedCode154.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.HoloCode155.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.MixedCode155.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.HoloCode156.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.MixedCode156.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.HoloCode157.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.MixedCode157.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.HoloCode158.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.MixedCode158.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.HoloCode159.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.MixedCode159.Rows000To005

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates

theorem holo_map_shape_code144 :
    directData.holoMaps[144]!.representative < 5 ∧
    directData.holoMaps[144]!.signs.size =
      directData.holoMaps[144]!.pairNumbers.size ∧
    directData.holoMaps[144]!.pairNumbers.size =
      ((holoCoordinates directData).gram 144).dimension := by
  exact Codes144Data.holo_shape_code144

theorem holo_rows_code144 :
    ∀ i : Fin ((holoCoordinates directData).gram 144).dimension,
      HoloRowSound directData (144 : Fin 256) i := by
  exact Codes144Data.holo_rows_code144

theorem mixed_map_shape_code144 :
    directData.mixedMaps[144]!.representative < 5 ∧
    directData.mixedMaps[144]!.signs.size =
      directData.mixedMaps[144]!.pairNumbers.size ∧
    directData.mixedMaps[144]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 144).dimension := by
  exact Codes144Data.mixed_shape_code144

theorem mixed_rows_code144 :
    ∀ i : Fin ((mixedCoordinates directData).gram 144).dimension,
      MixedRowSound directData (144 : Fin 256) i := by
  exact Codes144Data.mixed_rows_code144

theorem holo_map_shape_code145 :
    directData.holoMaps[145]!.representative < 5 ∧
    directData.holoMaps[145]!.signs.size =
      directData.holoMaps[145]!.pairNumbers.size ∧
    directData.holoMaps[145]!.pairNumbers.size =
      ((holoCoordinates directData).gram 145).dimension := by
  exact Codes144Data.holo_shape_code145

theorem holo_rows_code145 :
    ∀ i : Fin ((holoCoordinates directData).gram 145).dimension,
      HoloRowSound directData (145 : Fin 256) i := by
  exact Codes144Data.holo_rows_code145

theorem mixed_map_shape_code145 :
    directData.mixedMaps[145]!.representative < 5 ∧
    directData.mixedMaps[145]!.signs.size =
      directData.mixedMaps[145]!.pairNumbers.size ∧
    directData.mixedMaps[145]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 145).dimension := by
  exact Codes144Data.mixed_shape_code145

theorem mixed_rows_code145 :
    ∀ i : Fin ((mixedCoordinates directData).gram 145).dimension,
      MixedRowSound directData (145 : Fin 256) i := by
  exact Codes144Data.mixed_rows_code145

theorem holo_map_shape_code146 :
    directData.holoMaps[146]!.representative < 5 ∧
    directData.holoMaps[146]!.signs.size =
      directData.holoMaps[146]!.pairNumbers.size ∧
    directData.holoMaps[146]!.pairNumbers.size =
      ((holoCoordinates directData).gram 146).dimension := by
  exact Codes144Data.holo_shape_code146

theorem holo_rows_code146 :
    ∀ i : Fin ((holoCoordinates directData).gram 146).dimension,
      HoloRowSound directData (146 : Fin 256) i := by
  exact Codes144Data.holo_rows_code146

theorem mixed_map_shape_code146 :
    directData.mixedMaps[146]!.representative < 5 ∧
    directData.mixedMaps[146]!.signs.size =
      directData.mixedMaps[146]!.pairNumbers.size ∧
    directData.mixedMaps[146]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 146).dimension := by
  exact Codes144Data.mixed_shape_code146

theorem mixed_rows_code146 :
    ∀ i : Fin ((mixedCoordinates directData).gram 146).dimension,
      MixedRowSound directData (146 : Fin 256) i := by
  exact Codes144Data.mixed_rows_code146

theorem holo_map_shape_code147 :
    directData.holoMaps[147]!.representative < 5 ∧
    directData.holoMaps[147]!.signs.size =
      directData.holoMaps[147]!.pairNumbers.size ∧
    directData.holoMaps[147]!.pairNumbers.size =
      ((holoCoordinates directData).gram 147).dimension := by
  exact Codes144Data.holo_shape_code147

theorem holo_rows_code147 :
    ∀ i : Fin ((holoCoordinates directData).gram 147).dimension,
      HoloRowSound directData (147 : Fin 256) i := by
  exact Codes144Data.holo_rows_code147

theorem mixed_map_shape_code147 :
    directData.mixedMaps[147]!.representative < 5 ∧
    directData.mixedMaps[147]!.signs.size =
      directData.mixedMaps[147]!.pairNumbers.size ∧
    directData.mixedMaps[147]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 147).dimension := by
  exact Codes144Data.mixed_shape_code147

theorem mixed_rows_code147 :
    ∀ i : Fin ((mixedCoordinates directData).gram 147).dimension,
      MixedRowSound directData (147 : Fin 256) i := by
  exact Codes144Data.mixed_rows_code147

theorem holo_map_shape_code148 :
    directData.holoMaps[148]!.representative < 5 ∧
    directData.holoMaps[148]!.signs.size =
      directData.holoMaps[148]!.pairNumbers.size ∧
    directData.holoMaps[148]!.pairNumbers.size =
      ((holoCoordinates directData).gram 148).dimension := by
  exact Codes144Data.holo_shape_code148

theorem holo_rows_code148 :
    ∀ i : Fin ((holoCoordinates directData).gram 148).dimension,
      HoloRowSound directData (148 : Fin 256) i := by
  exact Codes144Data.holo_rows_code148

theorem mixed_map_shape_code148 :
    directData.mixedMaps[148]!.representative < 5 ∧
    directData.mixedMaps[148]!.signs.size =
      directData.mixedMaps[148]!.pairNumbers.size ∧
    directData.mixedMaps[148]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 148).dimension := by
  exact Codes144Data.mixed_shape_code148

theorem mixed_rows_code148 :
    ∀ i : Fin ((mixedCoordinates directData).gram 148).dimension,
      MixedRowSound directData (148 : Fin 256) i := by
  exact Codes144Data.mixed_rows_code148

theorem holo_map_shape_code149 :
    directData.holoMaps[149]!.representative < 5 ∧
    directData.holoMaps[149]!.signs.size =
      directData.holoMaps[149]!.pairNumbers.size ∧
    directData.holoMaps[149]!.pairNumbers.size =
      ((holoCoordinates directData).gram 149).dimension := by
  exact Codes144Data.holo_shape_code149

theorem holo_rows_code149 :
    ∀ i : Fin ((holoCoordinates directData).gram 149).dimension,
      HoloRowSound directData (149 : Fin 256) i := by
  exact Codes144Data.holo_rows_code149

theorem mixed_map_shape_code149 :
    directData.mixedMaps[149]!.representative < 5 ∧
    directData.mixedMaps[149]!.signs.size =
      directData.mixedMaps[149]!.pairNumbers.size ∧
    directData.mixedMaps[149]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 149).dimension := by
  exact Codes144Data.mixed_shape_code149

theorem mixed_rows_code149 :
    ∀ i : Fin ((mixedCoordinates directData).gram 149).dimension,
      MixedRowSound directData (149 : Fin 256) i := by
  exact Codes144Data.mixed_rows_code149

theorem holo_map_shape_code150 :
    directData.holoMaps[150]!.representative < 5 ∧
    directData.holoMaps[150]!.signs.size =
      directData.holoMaps[150]!.pairNumbers.size ∧
    directData.holoMaps[150]!.pairNumbers.size =
      ((holoCoordinates directData).gram 150).dimension := by
  exact Codes144Data.holo_shape_code150

theorem holo_rows_code150 :
    ∀ i : Fin ((holoCoordinates directData).gram 150).dimension,
      HoloRowSound directData (150 : Fin 256) i := by
  exact Codes144Data.holo_rows_code150

theorem mixed_map_shape_code150 :
    directData.mixedMaps[150]!.representative < 5 ∧
    directData.mixedMaps[150]!.signs.size =
      directData.mixedMaps[150]!.pairNumbers.size ∧
    directData.mixedMaps[150]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 150).dimension := by
  exact Codes144Data.mixed_shape_code150

theorem mixed_rows_code150 :
    ∀ i : Fin ((mixedCoordinates directData).gram 150).dimension,
      MixedRowSound directData (150 : Fin 256) i := by
  exact Codes144Data.mixed_rows_code150

theorem holo_map_shape_code151 :
    directData.holoMaps[151]!.representative < 5 ∧
    directData.holoMaps[151]!.signs.size =
      directData.holoMaps[151]!.pairNumbers.size ∧
    directData.holoMaps[151]!.pairNumbers.size =
      ((holoCoordinates directData).gram 151).dimension := by
  exact Codes144Data.holo_shape_code151

theorem holo_rows_code151 :
    ∀ i : Fin ((holoCoordinates directData).gram 151).dimension,
      HoloRowSound directData (151 : Fin 256) i := by
  exact Codes144Data.holo_rows_code151

theorem mixed_map_shape_code151 :
    directData.mixedMaps[151]!.representative < 5 ∧
    directData.mixedMaps[151]!.signs.size =
      directData.mixedMaps[151]!.pairNumbers.size ∧
    directData.mixedMaps[151]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 151).dimension := by
  exact Codes144Data.mixed_shape_code151

theorem mixed_rows_code151 :
    ∀ i : Fin ((mixedCoordinates directData).gram 151).dimension,
      MixedRowSound directData (151 : Fin 256) i := by
  exact Codes144Data.mixed_rows_code151

theorem holo_map_shape_code152 :
    directData.holoMaps[152]!.representative < 5 ∧
    directData.holoMaps[152]!.signs.size =
      directData.holoMaps[152]!.pairNumbers.size ∧
    directData.holoMaps[152]!.pairNumbers.size =
      ((holoCoordinates directData).gram 152).dimension := by
  exact Codes144Data.holo_shape_code152

theorem holo_rows_code152 :
    ∀ i : Fin ((holoCoordinates directData).gram 152).dimension,
      HoloRowSound directData (152 : Fin 256) i := by
  exact Codes144Data.holo_rows_code152

theorem mixed_map_shape_code152 :
    directData.mixedMaps[152]!.representative < 5 ∧
    directData.mixedMaps[152]!.signs.size =
      directData.mixedMaps[152]!.pairNumbers.size ∧
    directData.mixedMaps[152]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 152).dimension := by
  exact Codes144Data.mixed_shape_code152

theorem mixed_rows_code152 :
    ∀ i : Fin ((mixedCoordinates directData).gram 152).dimension,
      MixedRowSound directData (152 : Fin 256) i := by
  exact Codes144Data.mixed_rows_code152

theorem holo_map_shape_code153 :
    directData.holoMaps[153]!.representative < 5 ∧
    directData.holoMaps[153]!.signs.size =
      directData.holoMaps[153]!.pairNumbers.size ∧
    directData.holoMaps[153]!.pairNumbers.size =
      ((holoCoordinates directData).gram 153).dimension := by
  exact Codes144Data.holo_shape_code153

theorem holo_rows_code153 :
    ∀ i : Fin ((holoCoordinates directData).gram 153).dimension,
      HoloRowSound directData (153 : Fin 256) i := by
  exact Codes144Data.holo_rows_code153

theorem mixed_map_shape_code153 :
    directData.mixedMaps[153]!.representative < 5 ∧
    directData.mixedMaps[153]!.signs.size =
      directData.mixedMaps[153]!.pairNumbers.size ∧
    directData.mixedMaps[153]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 153).dimension := by
  exact Codes144Data.mixed_shape_code153

theorem mixed_rows_code153 :
    ∀ i : Fin ((mixedCoordinates directData).gram 153).dimension,
      MixedRowSound directData (153 : Fin 256) i := by
  exact Codes144Data.mixed_rows_code153

theorem holo_map_shape_code154 :
    directData.holoMaps[154]!.representative < 5 ∧
    directData.holoMaps[154]!.signs.size =
      directData.holoMaps[154]!.pairNumbers.size ∧
    directData.holoMaps[154]!.pairNumbers.size =
      ((holoCoordinates directData).gram 154).dimension := by
  exact Codes144Data.holo_shape_code154

theorem holo_rows_code154 :
    ∀ i : Fin ((holoCoordinates directData).gram 154).dimension,
      HoloRowSound directData (154 : Fin 256) i := by
  exact Codes144Data.holo_rows_code154

theorem mixed_map_shape_code154 :
    directData.mixedMaps[154]!.representative < 5 ∧
    directData.mixedMaps[154]!.signs.size =
      directData.mixedMaps[154]!.pairNumbers.size ∧
    directData.mixedMaps[154]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 154).dimension := by
  exact Codes144Data.mixed_shape_code154

theorem mixed_rows_code154 :
    ∀ i : Fin ((mixedCoordinates directData).gram 154).dimension,
      MixedRowSound directData (154 : Fin 256) i := by
  exact Codes144Data.mixed_rows_code154

theorem holo_map_shape_code155 :
    directData.holoMaps[155]!.representative < 5 ∧
    directData.holoMaps[155]!.signs.size =
      directData.holoMaps[155]!.pairNumbers.size ∧
    directData.holoMaps[155]!.pairNumbers.size =
      ((holoCoordinates directData).gram 155).dimension := by
  exact Codes144Data.holo_shape_code155

theorem holo_rows_code155 :
    ∀ i : Fin ((holoCoordinates directData).gram 155).dimension,
      HoloRowSound directData (155 : Fin 256) i := by
  exact Codes144Data.holo_rows_code155

theorem mixed_map_shape_code155 :
    directData.mixedMaps[155]!.representative < 5 ∧
    directData.mixedMaps[155]!.signs.size =
      directData.mixedMaps[155]!.pairNumbers.size ∧
    directData.mixedMaps[155]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 155).dimension := by
  exact Codes144Data.mixed_shape_code155

theorem mixed_rows_code155 :
    ∀ i : Fin ((mixedCoordinates directData).gram 155).dimension,
      MixedRowSound directData (155 : Fin 256) i := by
  exact Codes144Data.mixed_rows_code155

theorem holo_map_shape_code156 :
    directData.holoMaps[156]!.representative < 5 ∧
    directData.holoMaps[156]!.signs.size =
      directData.holoMaps[156]!.pairNumbers.size ∧
    directData.holoMaps[156]!.pairNumbers.size =
      ((holoCoordinates directData).gram 156).dimension := by
  exact Codes144Data.holo_shape_code156

theorem holo_rows_code156 :
    ∀ i : Fin ((holoCoordinates directData).gram 156).dimension,
      HoloRowSound directData (156 : Fin 256) i := by
  exact Codes144Data.holo_rows_code156

theorem mixed_map_shape_code156 :
    directData.mixedMaps[156]!.representative < 5 ∧
    directData.mixedMaps[156]!.signs.size =
      directData.mixedMaps[156]!.pairNumbers.size ∧
    directData.mixedMaps[156]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 156).dimension := by
  exact Codes144Data.mixed_shape_code156

theorem mixed_rows_code156 :
    ∀ i : Fin ((mixedCoordinates directData).gram 156).dimension,
      MixedRowSound directData (156 : Fin 256) i := by
  exact Codes144Data.mixed_rows_code156

theorem holo_map_shape_code157 :
    directData.holoMaps[157]!.representative < 5 ∧
    directData.holoMaps[157]!.signs.size =
      directData.holoMaps[157]!.pairNumbers.size ∧
    directData.holoMaps[157]!.pairNumbers.size =
      ((holoCoordinates directData).gram 157).dimension := by
  exact Codes144Data.holo_shape_code157

theorem holo_rows_code157 :
    ∀ i : Fin ((holoCoordinates directData).gram 157).dimension,
      HoloRowSound directData (157 : Fin 256) i := by
  exact Codes144Data.holo_rows_code157

theorem mixed_map_shape_code157 :
    directData.mixedMaps[157]!.representative < 5 ∧
    directData.mixedMaps[157]!.signs.size =
      directData.mixedMaps[157]!.pairNumbers.size ∧
    directData.mixedMaps[157]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 157).dimension := by
  exact Codes144Data.mixed_shape_code157

theorem mixed_rows_code157 :
    ∀ i : Fin ((mixedCoordinates directData).gram 157).dimension,
      MixedRowSound directData (157 : Fin 256) i := by
  exact Codes144Data.mixed_rows_code157

theorem holo_map_shape_code158 :
    directData.holoMaps[158]!.representative < 5 ∧
    directData.holoMaps[158]!.signs.size =
      directData.holoMaps[158]!.pairNumbers.size ∧
    directData.holoMaps[158]!.pairNumbers.size =
      ((holoCoordinates directData).gram 158).dimension := by
  exact Codes144Data.holo_shape_code158

theorem holo_rows_code158 :
    ∀ i : Fin ((holoCoordinates directData).gram 158).dimension,
      HoloRowSound directData (158 : Fin 256) i := by
  exact Codes144Data.holo_rows_code158

theorem mixed_map_shape_code158 :
    directData.mixedMaps[158]!.representative < 5 ∧
    directData.mixedMaps[158]!.signs.size =
      directData.mixedMaps[158]!.pairNumbers.size ∧
    directData.mixedMaps[158]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 158).dimension := by
  exact Codes144Data.mixed_shape_code158

theorem mixed_rows_code158 :
    ∀ i : Fin ((mixedCoordinates directData).gram 158).dimension,
      MixedRowSound directData (158 : Fin 256) i := by
  exact Codes144Data.mixed_rows_code158

theorem holo_map_shape_code159 :
    directData.holoMaps[159]!.representative < 5 ∧
    directData.holoMaps[159]!.signs.size =
      directData.holoMaps[159]!.pairNumbers.size ∧
    directData.holoMaps[159]!.pairNumbers.size =
      ((holoCoordinates directData).gram 159).dimension := by
  exact Codes144Data.holo_shape_code159

theorem holo_rows_code159 :
    ∀ i : Fin ((holoCoordinates directData).gram 159).dimension,
      HoloRowSound directData (159 : Fin 256) i := by
  exact Codes144Data.holo_rows_code159

theorem mixed_map_shape_code159 :
    directData.mixedMaps[159]!.representative < 5 ∧
    directData.mixedMaps[159]!.signs.size =
      directData.mixedMaps[159]!.pairNumbers.size ∧
    directData.mixedMaps[159]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 159).dimension := by
  exact Codes144Data.mixed_shape_code159

theorem mixed_rows_code159 :
    ∀ i : Fin ((mixedCoordinates directData).gram 159).dimension,
      MixedRowSound directData (159 : Fin 256) i := by
  exact Codes144Data.mixed_rows_code159

end PauliDirectGramDraft.FiniteBlockCertificates
