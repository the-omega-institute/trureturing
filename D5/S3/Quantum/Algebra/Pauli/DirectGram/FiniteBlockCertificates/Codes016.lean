/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code017 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016.holo_rows_code017
   digest: Exact holo_rows_code017 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Code016Pilot
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.HoloCode017.Rows000To019
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.MixedCode017.Rows000To039
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.HoloCode018.Rows000To013
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.MixedCode018.Rows000To027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.HoloCode019.Rows000To013
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.MixedCode019.Rows000To027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.HoloCode020.Rows000To013
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.MixedCode020.Rows000To027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.HoloCode021.Rows000To013
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.MixedCode021.Rows000To027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.HoloCode022.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.MixedCode022.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.HoloCode023.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.MixedCode023.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.HoloCode024.Rows000To013
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.MixedCode024.Rows000To027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.HoloCode025.Rows000To013
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.MixedCode025.Rows000To027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.HoloCode026.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.MixedCode026.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.HoloCode027.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.MixedCode027.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.HoloCode028.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.MixedCode028.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.HoloCode029.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.MixedCode029.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.HoloCode030.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.MixedCode030.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.HoloCode031.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.MixedCode031.Rows000To005

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates

theorem holo_map_shape_code017 :
    directData.holoMaps[17]!.representative < 5 ∧
    directData.holoMaps[17]!.signs.size =
      directData.holoMaps[17]!.pairNumbers.size ∧
    directData.holoMaps[17]!.pairNumbers.size =
      ((holoCoordinates directData).gram 17).dimension := by
  exact Codes016Data.holo_shape_code017

theorem holo_rows_code017 :
    ∀ i : Fin ((holoCoordinates directData).gram 17).dimension,
      HoloRowSound directData (17 : Fin 256) i := by
  exact Codes016Data.holo_rows_code017

theorem mixed_map_shape_code017 :
    directData.mixedMaps[17]!.representative < 5 ∧
    directData.mixedMaps[17]!.signs.size =
      directData.mixedMaps[17]!.pairNumbers.size ∧
    directData.mixedMaps[17]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 17).dimension := by
  exact Codes016Data.mixed_shape_code017

theorem mixed_rows_code017 :
    ∀ i : Fin ((mixedCoordinates directData).gram 17).dimension,
      MixedRowSound directData (17 : Fin 256) i := by
  exact Codes016Data.mixed_rows_code017

theorem holo_map_shape_code018 :
    directData.holoMaps[18]!.representative < 5 ∧
    directData.holoMaps[18]!.signs.size =
      directData.holoMaps[18]!.pairNumbers.size ∧
    directData.holoMaps[18]!.pairNumbers.size =
      ((holoCoordinates directData).gram 18).dimension := by
  exact Codes016Data.holo_shape_code018

theorem holo_rows_code018 :
    ∀ i : Fin ((holoCoordinates directData).gram 18).dimension,
      HoloRowSound directData (18 : Fin 256) i := by
  exact Codes016Data.holo_rows_code018

theorem mixed_map_shape_code018 :
    directData.mixedMaps[18]!.representative < 5 ∧
    directData.mixedMaps[18]!.signs.size =
      directData.mixedMaps[18]!.pairNumbers.size ∧
    directData.mixedMaps[18]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 18).dimension := by
  exact Codes016Data.mixed_shape_code018

theorem mixed_rows_code018 :
    ∀ i : Fin ((mixedCoordinates directData).gram 18).dimension,
      MixedRowSound directData (18 : Fin 256) i := by
  exact Codes016Data.mixed_rows_code018

theorem holo_map_shape_code019 :
    directData.holoMaps[19]!.representative < 5 ∧
    directData.holoMaps[19]!.signs.size =
      directData.holoMaps[19]!.pairNumbers.size ∧
    directData.holoMaps[19]!.pairNumbers.size =
      ((holoCoordinates directData).gram 19).dimension := by
  exact Codes016Data.holo_shape_code019

theorem holo_rows_code019 :
    ∀ i : Fin ((holoCoordinates directData).gram 19).dimension,
      HoloRowSound directData (19 : Fin 256) i := by
  exact Codes016Data.holo_rows_code019

theorem mixed_map_shape_code019 :
    directData.mixedMaps[19]!.representative < 5 ∧
    directData.mixedMaps[19]!.signs.size =
      directData.mixedMaps[19]!.pairNumbers.size ∧
    directData.mixedMaps[19]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 19).dimension := by
  exact Codes016Data.mixed_shape_code019

theorem mixed_rows_code019 :
    ∀ i : Fin ((mixedCoordinates directData).gram 19).dimension,
      MixedRowSound directData (19 : Fin 256) i := by
  exact Codes016Data.mixed_rows_code019

theorem holo_map_shape_code020 :
    directData.holoMaps[20]!.representative < 5 ∧
    directData.holoMaps[20]!.signs.size =
      directData.holoMaps[20]!.pairNumbers.size ∧
    directData.holoMaps[20]!.pairNumbers.size =
      ((holoCoordinates directData).gram 20).dimension := by
  exact Codes016Data.holo_shape_code020

theorem holo_rows_code020 :
    ∀ i : Fin ((holoCoordinates directData).gram 20).dimension,
      HoloRowSound directData (20 : Fin 256) i := by
  exact Codes016Data.holo_rows_code020

theorem mixed_map_shape_code020 :
    directData.mixedMaps[20]!.representative < 5 ∧
    directData.mixedMaps[20]!.signs.size =
      directData.mixedMaps[20]!.pairNumbers.size ∧
    directData.mixedMaps[20]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 20).dimension := by
  exact Codes016Data.mixed_shape_code020

theorem mixed_rows_code020 :
    ∀ i : Fin ((mixedCoordinates directData).gram 20).dimension,
      MixedRowSound directData (20 : Fin 256) i := by
  exact Codes016Data.mixed_rows_code020

theorem holo_map_shape_code021 :
    directData.holoMaps[21]!.representative < 5 ∧
    directData.holoMaps[21]!.signs.size =
      directData.holoMaps[21]!.pairNumbers.size ∧
    directData.holoMaps[21]!.pairNumbers.size =
      ((holoCoordinates directData).gram 21).dimension := by
  exact Codes016Data.holo_shape_code021

theorem holo_rows_code021 :
    ∀ i : Fin ((holoCoordinates directData).gram 21).dimension,
      HoloRowSound directData (21 : Fin 256) i := by
  exact Codes016Data.holo_rows_code021

theorem mixed_map_shape_code021 :
    directData.mixedMaps[21]!.representative < 5 ∧
    directData.mixedMaps[21]!.signs.size =
      directData.mixedMaps[21]!.pairNumbers.size ∧
    directData.mixedMaps[21]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 21).dimension := by
  exact Codes016Data.mixed_shape_code021

theorem mixed_rows_code021 :
    ∀ i : Fin ((mixedCoordinates directData).gram 21).dimension,
      MixedRowSound directData (21 : Fin 256) i := by
  exact Codes016Data.mixed_rows_code021

theorem holo_map_shape_code022 :
    directData.holoMaps[22]!.representative < 5 ∧
    directData.holoMaps[22]!.signs.size =
      directData.holoMaps[22]!.pairNumbers.size ∧
    directData.holoMaps[22]!.pairNumbers.size =
      ((holoCoordinates directData).gram 22).dimension := by
  exact Codes016Data.holo_shape_code022

theorem holo_rows_code022 :
    ∀ i : Fin ((holoCoordinates directData).gram 22).dimension,
      HoloRowSound directData (22 : Fin 256) i := by
  exact Codes016Data.holo_rows_code022

theorem mixed_map_shape_code022 :
    directData.mixedMaps[22]!.representative < 5 ∧
    directData.mixedMaps[22]!.signs.size =
      directData.mixedMaps[22]!.pairNumbers.size ∧
    directData.mixedMaps[22]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 22).dimension := by
  exact Codes016Data.mixed_shape_code022

theorem mixed_rows_code022 :
    ∀ i : Fin ((mixedCoordinates directData).gram 22).dimension,
      MixedRowSound directData (22 : Fin 256) i := by
  exact Codes016Data.mixed_rows_code022

theorem holo_map_shape_code023 :
    directData.holoMaps[23]!.representative < 5 ∧
    directData.holoMaps[23]!.signs.size =
      directData.holoMaps[23]!.pairNumbers.size ∧
    directData.holoMaps[23]!.pairNumbers.size =
      ((holoCoordinates directData).gram 23).dimension := by
  exact Codes016Data.holo_shape_code023

theorem holo_rows_code023 :
    ∀ i : Fin ((holoCoordinates directData).gram 23).dimension,
      HoloRowSound directData (23 : Fin 256) i := by
  exact Codes016Data.holo_rows_code023

theorem mixed_map_shape_code023 :
    directData.mixedMaps[23]!.representative < 5 ∧
    directData.mixedMaps[23]!.signs.size =
      directData.mixedMaps[23]!.pairNumbers.size ∧
    directData.mixedMaps[23]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 23).dimension := by
  exact Codes016Data.mixed_shape_code023

theorem mixed_rows_code023 :
    ∀ i : Fin ((mixedCoordinates directData).gram 23).dimension,
      MixedRowSound directData (23 : Fin 256) i := by
  exact Codes016Data.mixed_rows_code023

theorem holo_map_shape_code024 :
    directData.holoMaps[24]!.representative < 5 ∧
    directData.holoMaps[24]!.signs.size =
      directData.holoMaps[24]!.pairNumbers.size ∧
    directData.holoMaps[24]!.pairNumbers.size =
      ((holoCoordinates directData).gram 24).dimension := by
  exact Codes016Data.holo_shape_code024

theorem holo_rows_code024 :
    ∀ i : Fin ((holoCoordinates directData).gram 24).dimension,
      HoloRowSound directData (24 : Fin 256) i := by
  exact Codes016Data.holo_rows_code024

theorem mixed_map_shape_code024 :
    directData.mixedMaps[24]!.representative < 5 ∧
    directData.mixedMaps[24]!.signs.size =
      directData.mixedMaps[24]!.pairNumbers.size ∧
    directData.mixedMaps[24]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 24).dimension := by
  exact Codes016Data.mixed_shape_code024

theorem mixed_rows_code024 :
    ∀ i : Fin ((mixedCoordinates directData).gram 24).dimension,
      MixedRowSound directData (24 : Fin 256) i := by
  exact Codes016Data.mixed_rows_code024

theorem holo_map_shape_code025 :
    directData.holoMaps[25]!.representative < 5 ∧
    directData.holoMaps[25]!.signs.size =
      directData.holoMaps[25]!.pairNumbers.size ∧
    directData.holoMaps[25]!.pairNumbers.size =
      ((holoCoordinates directData).gram 25).dimension := by
  exact Codes016Data.holo_shape_code025

theorem holo_rows_code025 :
    ∀ i : Fin ((holoCoordinates directData).gram 25).dimension,
      HoloRowSound directData (25 : Fin 256) i := by
  exact Codes016Data.holo_rows_code025

theorem mixed_map_shape_code025 :
    directData.mixedMaps[25]!.representative < 5 ∧
    directData.mixedMaps[25]!.signs.size =
      directData.mixedMaps[25]!.pairNumbers.size ∧
    directData.mixedMaps[25]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 25).dimension := by
  exact Codes016Data.mixed_shape_code025

theorem mixed_rows_code025 :
    ∀ i : Fin ((mixedCoordinates directData).gram 25).dimension,
      MixedRowSound directData (25 : Fin 256) i := by
  exact Codes016Data.mixed_rows_code025

theorem holo_map_shape_code026 :
    directData.holoMaps[26]!.representative < 5 ∧
    directData.holoMaps[26]!.signs.size =
      directData.holoMaps[26]!.pairNumbers.size ∧
    directData.holoMaps[26]!.pairNumbers.size =
      ((holoCoordinates directData).gram 26).dimension := by
  exact Codes016Data.holo_shape_code026

theorem holo_rows_code026 :
    ∀ i : Fin ((holoCoordinates directData).gram 26).dimension,
      HoloRowSound directData (26 : Fin 256) i := by
  exact Codes016Data.holo_rows_code026

theorem mixed_map_shape_code026 :
    directData.mixedMaps[26]!.representative < 5 ∧
    directData.mixedMaps[26]!.signs.size =
      directData.mixedMaps[26]!.pairNumbers.size ∧
    directData.mixedMaps[26]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 26).dimension := by
  exact Codes016Data.mixed_shape_code026

theorem mixed_rows_code026 :
    ∀ i : Fin ((mixedCoordinates directData).gram 26).dimension,
      MixedRowSound directData (26 : Fin 256) i := by
  exact Codes016Data.mixed_rows_code026

theorem holo_map_shape_code027 :
    directData.holoMaps[27]!.representative < 5 ∧
    directData.holoMaps[27]!.signs.size =
      directData.holoMaps[27]!.pairNumbers.size ∧
    directData.holoMaps[27]!.pairNumbers.size =
      ((holoCoordinates directData).gram 27).dimension := by
  exact Codes016Data.holo_shape_code027

theorem holo_rows_code027 :
    ∀ i : Fin ((holoCoordinates directData).gram 27).dimension,
      HoloRowSound directData (27 : Fin 256) i := by
  exact Codes016Data.holo_rows_code027

theorem mixed_map_shape_code027 :
    directData.mixedMaps[27]!.representative < 5 ∧
    directData.mixedMaps[27]!.signs.size =
      directData.mixedMaps[27]!.pairNumbers.size ∧
    directData.mixedMaps[27]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 27).dimension := by
  exact Codes016Data.mixed_shape_code027

theorem mixed_rows_code027 :
    ∀ i : Fin ((mixedCoordinates directData).gram 27).dimension,
      MixedRowSound directData (27 : Fin 256) i := by
  exact Codes016Data.mixed_rows_code027

theorem holo_map_shape_code028 :
    directData.holoMaps[28]!.representative < 5 ∧
    directData.holoMaps[28]!.signs.size =
      directData.holoMaps[28]!.pairNumbers.size ∧
    directData.holoMaps[28]!.pairNumbers.size =
      ((holoCoordinates directData).gram 28).dimension := by
  exact Codes016Data.holo_shape_code028

theorem holo_rows_code028 :
    ∀ i : Fin ((holoCoordinates directData).gram 28).dimension,
      HoloRowSound directData (28 : Fin 256) i := by
  exact Codes016Data.holo_rows_code028

theorem mixed_map_shape_code028 :
    directData.mixedMaps[28]!.representative < 5 ∧
    directData.mixedMaps[28]!.signs.size =
      directData.mixedMaps[28]!.pairNumbers.size ∧
    directData.mixedMaps[28]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 28).dimension := by
  exact Codes016Data.mixed_shape_code028

theorem mixed_rows_code028 :
    ∀ i : Fin ((mixedCoordinates directData).gram 28).dimension,
      MixedRowSound directData (28 : Fin 256) i := by
  exact Codes016Data.mixed_rows_code028

theorem holo_map_shape_code029 :
    directData.holoMaps[29]!.representative < 5 ∧
    directData.holoMaps[29]!.signs.size =
      directData.holoMaps[29]!.pairNumbers.size ∧
    directData.holoMaps[29]!.pairNumbers.size =
      ((holoCoordinates directData).gram 29).dimension := by
  exact Codes016Data.holo_shape_code029

theorem holo_rows_code029 :
    ∀ i : Fin ((holoCoordinates directData).gram 29).dimension,
      HoloRowSound directData (29 : Fin 256) i := by
  exact Codes016Data.holo_rows_code029

theorem mixed_map_shape_code029 :
    directData.mixedMaps[29]!.representative < 5 ∧
    directData.mixedMaps[29]!.signs.size =
      directData.mixedMaps[29]!.pairNumbers.size ∧
    directData.mixedMaps[29]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 29).dimension := by
  exact Codes016Data.mixed_shape_code029

theorem mixed_rows_code029 :
    ∀ i : Fin ((mixedCoordinates directData).gram 29).dimension,
      MixedRowSound directData (29 : Fin 256) i := by
  exact Codes016Data.mixed_rows_code029

theorem holo_map_shape_code030 :
    directData.holoMaps[30]!.representative < 5 ∧
    directData.holoMaps[30]!.signs.size =
      directData.holoMaps[30]!.pairNumbers.size ∧
    directData.holoMaps[30]!.pairNumbers.size =
      ((holoCoordinates directData).gram 30).dimension := by
  exact Codes016Data.holo_shape_code030

theorem holo_rows_code030 :
    ∀ i : Fin ((holoCoordinates directData).gram 30).dimension,
      HoloRowSound directData (30 : Fin 256) i := by
  exact Codes016Data.holo_rows_code030

theorem mixed_map_shape_code030 :
    directData.mixedMaps[30]!.representative < 5 ∧
    directData.mixedMaps[30]!.signs.size =
      directData.mixedMaps[30]!.pairNumbers.size ∧
    directData.mixedMaps[30]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 30).dimension := by
  exact Codes016Data.mixed_shape_code030

theorem mixed_rows_code030 :
    ∀ i : Fin ((mixedCoordinates directData).gram 30).dimension,
      MixedRowSound directData (30 : Fin 256) i := by
  exact Codes016Data.mixed_rows_code030

theorem holo_map_shape_code031 :
    directData.holoMaps[31]!.representative < 5 ∧
    directData.holoMaps[31]!.signs.size =
      directData.holoMaps[31]!.pairNumbers.size ∧
    directData.holoMaps[31]!.pairNumbers.size =
      ((holoCoordinates directData).gram 31).dimension := by
  exact Codes016Data.holo_shape_code031

theorem holo_rows_code031 :
    ∀ i : Fin ((holoCoordinates directData).gram 31).dimension,
      HoloRowSound directData (31 : Fin 256) i := by
  exact Codes016Data.holo_rows_code031

theorem mixed_map_shape_code031 :
    directData.mixedMaps[31]!.representative < 5 ∧
    directData.mixedMaps[31]!.signs.size =
      directData.mixedMaps[31]!.pairNumbers.size ∧
    directData.mixedMaps[31]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 31).dimension := by
  exact Codes016Data.mixed_shape_code031

theorem mixed_rows_code031 :
    ∀ i : Fin ((mixedCoordinates directData).gram 31).dimension,
      MixedRowSound directData (31 : Fin 256) i := by
  exact Codes016Data.mixed_rows_code031

end PauliDirectGramDraft.FiniteBlockCertificates
