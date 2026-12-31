/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code048 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048.holo_rows_code048
   digest: Exact holo_rows_code048 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.HoloCode048.Rows000To013
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.MixedCode048.Rows000To027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.HoloCode049.Rows000To013
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.MixedCode049.Rows000To027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.HoloCode050.Rows000To013
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.MixedCode050.Rows000To027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.HoloCode051.Rows000To013
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.MixedCode051.Rows000To027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.HoloCode052.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.MixedCode052.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.HoloCode053.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.MixedCode053.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.HoloCode054.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.MixedCode054.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.HoloCode055.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.MixedCode055.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.HoloCode056.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.MixedCode056.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.HoloCode057.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.MixedCode057.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.HoloCode058.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.MixedCode058.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.HoloCode059.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.MixedCode059.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.HoloCode060.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.MixedCode060.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.HoloCode061.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.MixedCode061.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.HoloCode062.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.MixedCode062.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.HoloCode063.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.MixedCode063.Rows000To005

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates

theorem holo_map_shape_code048 :
    directData.holoMaps[48]!.representative < 5 ∧
    directData.holoMaps[48]!.signs.size =
      directData.holoMaps[48]!.pairNumbers.size ∧
    directData.holoMaps[48]!.pairNumbers.size =
      ((holoCoordinates directData).gram 48).dimension := by
  exact Codes048Data.holo_shape_code048

theorem holo_rows_code048 :
    ∀ i : Fin ((holoCoordinates directData).gram 48).dimension,
      HoloRowSound directData (48 : Fin 256) i := by
  exact Codes048Data.holo_rows_code048

theorem mixed_map_shape_code048 :
    directData.mixedMaps[48]!.representative < 5 ∧
    directData.mixedMaps[48]!.signs.size =
      directData.mixedMaps[48]!.pairNumbers.size ∧
    directData.mixedMaps[48]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 48).dimension := by
  exact Codes048Data.mixed_shape_code048

theorem mixed_rows_code048 :
    ∀ i : Fin ((mixedCoordinates directData).gram 48).dimension,
      MixedRowSound directData (48 : Fin 256) i := by
  exact Codes048Data.mixed_rows_code048

theorem holo_map_shape_code049 :
    directData.holoMaps[49]!.representative < 5 ∧
    directData.holoMaps[49]!.signs.size =
      directData.holoMaps[49]!.pairNumbers.size ∧
    directData.holoMaps[49]!.pairNumbers.size =
      ((holoCoordinates directData).gram 49).dimension := by
  exact Codes048Data.holo_shape_code049

theorem holo_rows_code049 :
    ∀ i : Fin ((holoCoordinates directData).gram 49).dimension,
      HoloRowSound directData (49 : Fin 256) i := by
  exact Codes048Data.holo_rows_code049

theorem mixed_map_shape_code049 :
    directData.mixedMaps[49]!.representative < 5 ∧
    directData.mixedMaps[49]!.signs.size =
      directData.mixedMaps[49]!.pairNumbers.size ∧
    directData.mixedMaps[49]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 49).dimension := by
  exact Codes048Data.mixed_shape_code049

theorem mixed_rows_code049 :
    ∀ i : Fin ((mixedCoordinates directData).gram 49).dimension,
      MixedRowSound directData (49 : Fin 256) i := by
  exact Codes048Data.mixed_rows_code049

theorem holo_map_shape_code050 :
    directData.holoMaps[50]!.representative < 5 ∧
    directData.holoMaps[50]!.signs.size =
      directData.holoMaps[50]!.pairNumbers.size ∧
    directData.holoMaps[50]!.pairNumbers.size =
      ((holoCoordinates directData).gram 50).dimension := by
  exact Codes048Data.holo_shape_code050

theorem holo_rows_code050 :
    ∀ i : Fin ((holoCoordinates directData).gram 50).dimension,
      HoloRowSound directData (50 : Fin 256) i := by
  exact Codes048Data.holo_rows_code050

theorem mixed_map_shape_code050 :
    directData.mixedMaps[50]!.representative < 5 ∧
    directData.mixedMaps[50]!.signs.size =
      directData.mixedMaps[50]!.pairNumbers.size ∧
    directData.mixedMaps[50]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 50).dimension := by
  exact Codes048Data.mixed_shape_code050

theorem mixed_rows_code050 :
    ∀ i : Fin ((mixedCoordinates directData).gram 50).dimension,
      MixedRowSound directData (50 : Fin 256) i := by
  exact Codes048Data.mixed_rows_code050

theorem holo_map_shape_code051 :
    directData.holoMaps[51]!.representative < 5 ∧
    directData.holoMaps[51]!.signs.size =
      directData.holoMaps[51]!.pairNumbers.size ∧
    directData.holoMaps[51]!.pairNumbers.size =
      ((holoCoordinates directData).gram 51).dimension := by
  exact Codes048Data.holo_shape_code051

theorem holo_rows_code051 :
    ∀ i : Fin ((holoCoordinates directData).gram 51).dimension,
      HoloRowSound directData (51 : Fin 256) i := by
  exact Codes048Data.holo_rows_code051

theorem mixed_map_shape_code051 :
    directData.mixedMaps[51]!.representative < 5 ∧
    directData.mixedMaps[51]!.signs.size =
      directData.mixedMaps[51]!.pairNumbers.size ∧
    directData.mixedMaps[51]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 51).dimension := by
  exact Codes048Data.mixed_shape_code051

theorem mixed_rows_code051 :
    ∀ i : Fin ((mixedCoordinates directData).gram 51).dimension,
      MixedRowSound directData (51 : Fin 256) i := by
  exact Codes048Data.mixed_rows_code051

theorem holo_map_shape_code052 :
    directData.holoMaps[52]!.representative < 5 ∧
    directData.holoMaps[52]!.signs.size =
      directData.holoMaps[52]!.pairNumbers.size ∧
    directData.holoMaps[52]!.pairNumbers.size =
      ((holoCoordinates directData).gram 52).dimension := by
  exact Codes048Data.holo_shape_code052

theorem holo_rows_code052 :
    ∀ i : Fin ((holoCoordinates directData).gram 52).dimension,
      HoloRowSound directData (52 : Fin 256) i := by
  exact Codes048Data.holo_rows_code052

theorem mixed_map_shape_code052 :
    directData.mixedMaps[52]!.representative < 5 ∧
    directData.mixedMaps[52]!.signs.size =
      directData.mixedMaps[52]!.pairNumbers.size ∧
    directData.mixedMaps[52]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 52).dimension := by
  exact Codes048Data.mixed_shape_code052

theorem mixed_rows_code052 :
    ∀ i : Fin ((mixedCoordinates directData).gram 52).dimension,
      MixedRowSound directData (52 : Fin 256) i := by
  exact Codes048Data.mixed_rows_code052

theorem holo_map_shape_code053 :
    directData.holoMaps[53]!.representative < 5 ∧
    directData.holoMaps[53]!.signs.size =
      directData.holoMaps[53]!.pairNumbers.size ∧
    directData.holoMaps[53]!.pairNumbers.size =
      ((holoCoordinates directData).gram 53).dimension := by
  exact Codes048Data.holo_shape_code053

theorem holo_rows_code053 :
    ∀ i : Fin ((holoCoordinates directData).gram 53).dimension,
      HoloRowSound directData (53 : Fin 256) i := by
  exact Codes048Data.holo_rows_code053

theorem mixed_map_shape_code053 :
    directData.mixedMaps[53]!.representative < 5 ∧
    directData.mixedMaps[53]!.signs.size =
      directData.mixedMaps[53]!.pairNumbers.size ∧
    directData.mixedMaps[53]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 53).dimension := by
  exact Codes048Data.mixed_shape_code053

theorem mixed_rows_code053 :
    ∀ i : Fin ((mixedCoordinates directData).gram 53).dimension,
      MixedRowSound directData (53 : Fin 256) i := by
  exact Codes048Data.mixed_rows_code053

theorem holo_map_shape_code054 :
    directData.holoMaps[54]!.representative < 5 ∧
    directData.holoMaps[54]!.signs.size =
      directData.holoMaps[54]!.pairNumbers.size ∧
    directData.holoMaps[54]!.pairNumbers.size =
      ((holoCoordinates directData).gram 54).dimension := by
  exact Codes048Data.holo_shape_code054

theorem holo_rows_code054 :
    ∀ i : Fin ((holoCoordinates directData).gram 54).dimension,
      HoloRowSound directData (54 : Fin 256) i := by
  exact Codes048Data.holo_rows_code054

theorem mixed_map_shape_code054 :
    directData.mixedMaps[54]!.representative < 5 ∧
    directData.mixedMaps[54]!.signs.size =
      directData.mixedMaps[54]!.pairNumbers.size ∧
    directData.mixedMaps[54]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 54).dimension := by
  exact Codes048Data.mixed_shape_code054

theorem mixed_rows_code054 :
    ∀ i : Fin ((mixedCoordinates directData).gram 54).dimension,
      MixedRowSound directData (54 : Fin 256) i := by
  exact Codes048Data.mixed_rows_code054

theorem holo_map_shape_code055 :
    directData.holoMaps[55]!.representative < 5 ∧
    directData.holoMaps[55]!.signs.size =
      directData.holoMaps[55]!.pairNumbers.size ∧
    directData.holoMaps[55]!.pairNumbers.size =
      ((holoCoordinates directData).gram 55).dimension := by
  exact Codes048Data.holo_shape_code055

theorem holo_rows_code055 :
    ∀ i : Fin ((holoCoordinates directData).gram 55).dimension,
      HoloRowSound directData (55 : Fin 256) i := by
  exact Codes048Data.holo_rows_code055

theorem mixed_map_shape_code055 :
    directData.mixedMaps[55]!.representative < 5 ∧
    directData.mixedMaps[55]!.signs.size =
      directData.mixedMaps[55]!.pairNumbers.size ∧
    directData.mixedMaps[55]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 55).dimension := by
  exact Codes048Data.mixed_shape_code055

theorem mixed_rows_code055 :
    ∀ i : Fin ((mixedCoordinates directData).gram 55).dimension,
      MixedRowSound directData (55 : Fin 256) i := by
  exact Codes048Data.mixed_rows_code055

theorem holo_map_shape_code056 :
    directData.holoMaps[56]!.representative < 5 ∧
    directData.holoMaps[56]!.signs.size =
      directData.holoMaps[56]!.pairNumbers.size ∧
    directData.holoMaps[56]!.pairNumbers.size =
      ((holoCoordinates directData).gram 56).dimension := by
  exact Codes048Data.holo_shape_code056

theorem holo_rows_code056 :
    ∀ i : Fin ((holoCoordinates directData).gram 56).dimension,
      HoloRowSound directData (56 : Fin 256) i := by
  exact Codes048Data.holo_rows_code056

theorem mixed_map_shape_code056 :
    directData.mixedMaps[56]!.representative < 5 ∧
    directData.mixedMaps[56]!.signs.size =
      directData.mixedMaps[56]!.pairNumbers.size ∧
    directData.mixedMaps[56]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 56).dimension := by
  exact Codes048Data.mixed_shape_code056

theorem mixed_rows_code056 :
    ∀ i : Fin ((mixedCoordinates directData).gram 56).dimension,
      MixedRowSound directData (56 : Fin 256) i := by
  exact Codes048Data.mixed_rows_code056

theorem holo_map_shape_code057 :
    directData.holoMaps[57]!.representative < 5 ∧
    directData.holoMaps[57]!.signs.size =
      directData.holoMaps[57]!.pairNumbers.size ∧
    directData.holoMaps[57]!.pairNumbers.size =
      ((holoCoordinates directData).gram 57).dimension := by
  exact Codes048Data.holo_shape_code057

theorem holo_rows_code057 :
    ∀ i : Fin ((holoCoordinates directData).gram 57).dimension,
      HoloRowSound directData (57 : Fin 256) i := by
  exact Codes048Data.holo_rows_code057

theorem mixed_map_shape_code057 :
    directData.mixedMaps[57]!.representative < 5 ∧
    directData.mixedMaps[57]!.signs.size =
      directData.mixedMaps[57]!.pairNumbers.size ∧
    directData.mixedMaps[57]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 57).dimension := by
  exact Codes048Data.mixed_shape_code057

theorem mixed_rows_code057 :
    ∀ i : Fin ((mixedCoordinates directData).gram 57).dimension,
      MixedRowSound directData (57 : Fin 256) i := by
  exact Codes048Data.mixed_rows_code057

theorem holo_map_shape_code058 :
    directData.holoMaps[58]!.representative < 5 ∧
    directData.holoMaps[58]!.signs.size =
      directData.holoMaps[58]!.pairNumbers.size ∧
    directData.holoMaps[58]!.pairNumbers.size =
      ((holoCoordinates directData).gram 58).dimension := by
  exact Codes048Data.holo_shape_code058

theorem holo_rows_code058 :
    ∀ i : Fin ((holoCoordinates directData).gram 58).dimension,
      HoloRowSound directData (58 : Fin 256) i := by
  exact Codes048Data.holo_rows_code058

theorem mixed_map_shape_code058 :
    directData.mixedMaps[58]!.representative < 5 ∧
    directData.mixedMaps[58]!.signs.size =
      directData.mixedMaps[58]!.pairNumbers.size ∧
    directData.mixedMaps[58]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 58).dimension := by
  exact Codes048Data.mixed_shape_code058

theorem mixed_rows_code058 :
    ∀ i : Fin ((mixedCoordinates directData).gram 58).dimension,
      MixedRowSound directData (58 : Fin 256) i := by
  exact Codes048Data.mixed_rows_code058

theorem holo_map_shape_code059 :
    directData.holoMaps[59]!.representative < 5 ∧
    directData.holoMaps[59]!.signs.size =
      directData.holoMaps[59]!.pairNumbers.size ∧
    directData.holoMaps[59]!.pairNumbers.size =
      ((holoCoordinates directData).gram 59).dimension := by
  exact Codes048Data.holo_shape_code059

theorem holo_rows_code059 :
    ∀ i : Fin ((holoCoordinates directData).gram 59).dimension,
      HoloRowSound directData (59 : Fin 256) i := by
  exact Codes048Data.holo_rows_code059

theorem mixed_map_shape_code059 :
    directData.mixedMaps[59]!.representative < 5 ∧
    directData.mixedMaps[59]!.signs.size =
      directData.mixedMaps[59]!.pairNumbers.size ∧
    directData.mixedMaps[59]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 59).dimension := by
  exact Codes048Data.mixed_shape_code059

theorem mixed_rows_code059 :
    ∀ i : Fin ((mixedCoordinates directData).gram 59).dimension,
      MixedRowSound directData (59 : Fin 256) i := by
  exact Codes048Data.mixed_rows_code059

theorem holo_map_shape_code060 :
    directData.holoMaps[60]!.representative < 5 ∧
    directData.holoMaps[60]!.signs.size =
      directData.holoMaps[60]!.pairNumbers.size ∧
    directData.holoMaps[60]!.pairNumbers.size =
      ((holoCoordinates directData).gram 60).dimension := by
  exact Codes048Data.holo_shape_code060

theorem holo_rows_code060 :
    ∀ i : Fin ((holoCoordinates directData).gram 60).dimension,
      HoloRowSound directData (60 : Fin 256) i := by
  exact Codes048Data.holo_rows_code060

theorem mixed_map_shape_code060 :
    directData.mixedMaps[60]!.representative < 5 ∧
    directData.mixedMaps[60]!.signs.size =
      directData.mixedMaps[60]!.pairNumbers.size ∧
    directData.mixedMaps[60]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 60).dimension := by
  exact Codes048Data.mixed_shape_code060

theorem mixed_rows_code060 :
    ∀ i : Fin ((mixedCoordinates directData).gram 60).dimension,
      MixedRowSound directData (60 : Fin 256) i := by
  exact Codes048Data.mixed_rows_code060

theorem holo_map_shape_code061 :
    directData.holoMaps[61]!.representative < 5 ∧
    directData.holoMaps[61]!.signs.size =
      directData.holoMaps[61]!.pairNumbers.size ∧
    directData.holoMaps[61]!.pairNumbers.size =
      ((holoCoordinates directData).gram 61).dimension := by
  exact Codes048Data.holo_shape_code061

theorem holo_rows_code061 :
    ∀ i : Fin ((holoCoordinates directData).gram 61).dimension,
      HoloRowSound directData (61 : Fin 256) i := by
  exact Codes048Data.holo_rows_code061

theorem mixed_map_shape_code061 :
    directData.mixedMaps[61]!.representative < 5 ∧
    directData.mixedMaps[61]!.signs.size =
      directData.mixedMaps[61]!.pairNumbers.size ∧
    directData.mixedMaps[61]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 61).dimension := by
  exact Codes048Data.mixed_shape_code061

theorem mixed_rows_code061 :
    ∀ i : Fin ((mixedCoordinates directData).gram 61).dimension,
      MixedRowSound directData (61 : Fin 256) i := by
  exact Codes048Data.mixed_rows_code061

theorem holo_map_shape_code062 :
    directData.holoMaps[62]!.representative < 5 ∧
    directData.holoMaps[62]!.signs.size =
      directData.holoMaps[62]!.pairNumbers.size ∧
    directData.holoMaps[62]!.pairNumbers.size =
      ((holoCoordinates directData).gram 62).dimension := by
  exact Codes048Data.holo_shape_code062

theorem holo_rows_code062 :
    ∀ i : Fin ((holoCoordinates directData).gram 62).dimension,
      HoloRowSound directData (62 : Fin 256) i := by
  exact Codes048Data.holo_rows_code062

theorem mixed_map_shape_code062 :
    directData.mixedMaps[62]!.representative < 5 ∧
    directData.mixedMaps[62]!.signs.size =
      directData.mixedMaps[62]!.pairNumbers.size ∧
    directData.mixedMaps[62]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 62).dimension := by
  exact Codes048Data.mixed_shape_code062

theorem mixed_rows_code062 :
    ∀ i : Fin ((mixedCoordinates directData).gram 62).dimension,
      MixedRowSound directData (62 : Fin 256) i := by
  exact Codes048Data.mixed_rows_code062

theorem holo_map_shape_code063 :
    directData.holoMaps[63]!.representative < 5 ∧
    directData.holoMaps[63]!.signs.size =
      directData.holoMaps[63]!.pairNumbers.size ∧
    directData.holoMaps[63]!.pairNumbers.size =
      ((holoCoordinates directData).gram 63).dimension := by
  exact Codes048Data.holo_shape_code063

theorem holo_rows_code063 :
    ∀ i : Fin ((holoCoordinates directData).gram 63).dimension,
      HoloRowSound directData (63 : Fin 256) i := by
  exact Codes048Data.holo_rows_code063

theorem mixed_map_shape_code063 :
    directData.mixedMaps[63]!.representative < 5 ∧
    directData.mixedMaps[63]!.signs.size =
      directData.mixedMaps[63]!.pairNumbers.size ∧
    directData.mixedMaps[63]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 63).dimension := by
  exact Codes048Data.mixed_shape_code063

theorem mixed_rows_code063 :
    ∀ i : Fin ((mixedCoordinates directData).gram 63).dimension,
      MixedRowSound directData (63 : Fin 256) i := by
  exact Codes048Data.mixed_rows_code063

end PauliDirectGramDraft.FiniteBlockCertificates
