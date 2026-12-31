/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code080 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080.holo_rows_code080
   digest: Exact holo_rows_code080 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.HoloCode080.Rows000To013
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.MixedCode080.Rows000To027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.HoloCode081.Rows000To013
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.MixedCode081.Rows000To027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.HoloCode082.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.MixedCode082.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.HoloCode083.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.MixedCode083.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.HoloCode084.Rows000To013
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.MixedCode084.Rows000To027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.HoloCode085.Rows000To013
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.MixedCode085.Rows000To027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.HoloCode086.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.MixedCode086.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.HoloCode087.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.MixedCode087.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.HoloCode088.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.MixedCode088.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.HoloCode089.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.MixedCode089.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.HoloCode090.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.MixedCode090.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.HoloCode091.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.MixedCode091.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.HoloCode092.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.MixedCode092.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.HoloCode093.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.MixedCode093.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.HoloCode094.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.MixedCode094.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.HoloCode095.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.MixedCode095.Rows000To005

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates

theorem holo_map_shape_code080 :
    directData.holoMaps[80]!.representative < 5 ∧
    directData.holoMaps[80]!.signs.size =
      directData.holoMaps[80]!.pairNumbers.size ∧
    directData.holoMaps[80]!.pairNumbers.size =
      ((holoCoordinates directData).gram 80).dimension := by
  exact Codes080Data.holo_shape_code080

theorem holo_rows_code080 :
    ∀ i : Fin ((holoCoordinates directData).gram 80).dimension,
      HoloRowSound directData (80 : Fin 256) i := by
  exact Codes080Data.holo_rows_code080

theorem mixed_map_shape_code080 :
    directData.mixedMaps[80]!.representative < 5 ∧
    directData.mixedMaps[80]!.signs.size =
      directData.mixedMaps[80]!.pairNumbers.size ∧
    directData.mixedMaps[80]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 80).dimension := by
  exact Codes080Data.mixed_shape_code080

theorem mixed_rows_code080 :
    ∀ i : Fin ((mixedCoordinates directData).gram 80).dimension,
      MixedRowSound directData (80 : Fin 256) i := by
  exact Codes080Data.mixed_rows_code080

theorem holo_map_shape_code081 :
    directData.holoMaps[81]!.representative < 5 ∧
    directData.holoMaps[81]!.signs.size =
      directData.holoMaps[81]!.pairNumbers.size ∧
    directData.holoMaps[81]!.pairNumbers.size =
      ((holoCoordinates directData).gram 81).dimension := by
  exact Codes080Data.holo_shape_code081

theorem holo_rows_code081 :
    ∀ i : Fin ((holoCoordinates directData).gram 81).dimension,
      HoloRowSound directData (81 : Fin 256) i := by
  exact Codes080Data.holo_rows_code081

theorem mixed_map_shape_code081 :
    directData.mixedMaps[81]!.representative < 5 ∧
    directData.mixedMaps[81]!.signs.size =
      directData.mixedMaps[81]!.pairNumbers.size ∧
    directData.mixedMaps[81]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 81).dimension := by
  exact Codes080Data.mixed_shape_code081

theorem mixed_rows_code081 :
    ∀ i : Fin ((mixedCoordinates directData).gram 81).dimension,
      MixedRowSound directData (81 : Fin 256) i := by
  exact Codes080Data.mixed_rows_code081

theorem holo_map_shape_code082 :
    directData.holoMaps[82]!.representative < 5 ∧
    directData.holoMaps[82]!.signs.size =
      directData.holoMaps[82]!.pairNumbers.size ∧
    directData.holoMaps[82]!.pairNumbers.size =
      ((holoCoordinates directData).gram 82).dimension := by
  exact Codes080Data.holo_shape_code082

theorem holo_rows_code082 :
    ∀ i : Fin ((holoCoordinates directData).gram 82).dimension,
      HoloRowSound directData (82 : Fin 256) i := by
  exact Codes080Data.holo_rows_code082

theorem mixed_map_shape_code082 :
    directData.mixedMaps[82]!.representative < 5 ∧
    directData.mixedMaps[82]!.signs.size =
      directData.mixedMaps[82]!.pairNumbers.size ∧
    directData.mixedMaps[82]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 82).dimension := by
  exact Codes080Data.mixed_shape_code082

theorem mixed_rows_code082 :
    ∀ i : Fin ((mixedCoordinates directData).gram 82).dimension,
      MixedRowSound directData (82 : Fin 256) i := by
  exact Codes080Data.mixed_rows_code082

theorem holo_map_shape_code083 :
    directData.holoMaps[83]!.representative < 5 ∧
    directData.holoMaps[83]!.signs.size =
      directData.holoMaps[83]!.pairNumbers.size ∧
    directData.holoMaps[83]!.pairNumbers.size =
      ((holoCoordinates directData).gram 83).dimension := by
  exact Codes080Data.holo_shape_code083

theorem holo_rows_code083 :
    ∀ i : Fin ((holoCoordinates directData).gram 83).dimension,
      HoloRowSound directData (83 : Fin 256) i := by
  exact Codes080Data.holo_rows_code083

theorem mixed_map_shape_code083 :
    directData.mixedMaps[83]!.representative < 5 ∧
    directData.mixedMaps[83]!.signs.size =
      directData.mixedMaps[83]!.pairNumbers.size ∧
    directData.mixedMaps[83]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 83).dimension := by
  exact Codes080Data.mixed_shape_code083

theorem mixed_rows_code083 :
    ∀ i : Fin ((mixedCoordinates directData).gram 83).dimension,
      MixedRowSound directData (83 : Fin 256) i := by
  exact Codes080Data.mixed_rows_code083

theorem holo_map_shape_code084 :
    directData.holoMaps[84]!.representative < 5 ∧
    directData.holoMaps[84]!.signs.size =
      directData.holoMaps[84]!.pairNumbers.size ∧
    directData.holoMaps[84]!.pairNumbers.size =
      ((holoCoordinates directData).gram 84).dimension := by
  exact Codes080Data.holo_shape_code084

theorem holo_rows_code084 :
    ∀ i : Fin ((holoCoordinates directData).gram 84).dimension,
      HoloRowSound directData (84 : Fin 256) i := by
  exact Codes080Data.holo_rows_code084

theorem mixed_map_shape_code084 :
    directData.mixedMaps[84]!.representative < 5 ∧
    directData.mixedMaps[84]!.signs.size =
      directData.mixedMaps[84]!.pairNumbers.size ∧
    directData.mixedMaps[84]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 84).dimension := by
  exact Codes080Data.mixed_shape_code084

theorem mixed_rows_code084 :
    ∀ i : Fin ((mixedCoordinates directData).gram 84).dimension,
      MixedRowSound directData (84 : Fin 256) i := by
  exact Codes080Data.mixed_rows_code084

theorem holo_map_shape_code085 :
    directData.holoMaps[85]!.representative < 5 ∧
    directData.holoMaps[85]!.signs.size =
      directData.holoMaps[85]!.pairNumbers.size ∧
    directData.holoMaps[85]!.pairNumbers.size =
      ((holoCoordinates directData).gram 85).dimension := by
  exact Codes080Data.holo_shape_code085

theorem holo_rows_code085 :
    ∀ i : Fin ((holoCoordinates directData).gram 85).dimension,
      HoloRowSound directData (85 : Fin 256) i := by
  exact Codes080Data.holo_rows_code085

theorem mixed_map_shape_code085 :
    directData.mixedMaps[85]!.representative < 5 ∧
    directData.mixedMaps[85]!.signs.size =
      directData.mixedMaps[85]!.pairNumbers.size ∧
    directData.mixedMaps[85]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 85).dimension := by
  exact Codes080Data.mixed_shape_code085

theorem mixed_rows_code085 :
    ∀ i : Fin ((mixedCoordinates directData).gram 85).dimension,
      MixedRowSound directData (85 : Fin 256) i := by
  exact Codes080Data.mixed_rows_code085

theorem holo_map_shape_code086 :
    directData.holoMaps[86]!.representative < 5 ∧
    directData.holoMaps[86]!.signs.size =
      directData.holoMaps[86]!.pairNumbers.size ∧
    directData.holoMaps[86]!.pairNumbers.size =
      ((holoCoordinates directData).gram 86).dimension := by
  exact Codes080Data.holo_shape_code086

theorem holo_rows_code086 :
    ∀ i : Fin ((holoCoordinates directData).gram 86).dimension,
      HoloRowSound directData (86 : Fin 256) i := by
  exact Codes080Data.holo_rows_code086

theorem mixed_map_shape_code086 :
    directData.mixedMaps[86]!.representative < 5 ∧
    directData.mixedMaps[86]!.signs.size =
      directData.mixedMaps[86]!.pairNumbers.size ∧
    directData.mixedMaps[86]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 86).dimension := by
  exact Codes080Data.mixed_shape_code086

theorem mixed_rows_code086 :
    ∀ i : Fin ((mixedCoordinates directData).gram 86).dimension,
      MixedRowSound directData (86 : Fin 256) i := by
  exact Codes080Data.mixed_rows_code086

theorem holo_map_shape_code087 :
    directData.holoMaps[87]!.representative < 5 ∧
    directData.holoMaps[87]!.signs.size =
      directData.holoMaps[87]!.pairNumbers.size ∧
    directData.holoMaps[87]!.pairNumbers.size =
      ((holoCoordinates directData).gram 87).dimension := by
  exact Codes080Data.holo_shape_code087

theorem holo_rows_code087 :
    ∀ i : Fin ((holoCoordinates directData).gram 87).dimension,
      HoloRowSound directData (87 : Fin 256) i := by
  exact Codes080Data.holo_rows_code087

theorem mixed_map_shape_code087 :
    directData.mixedMaps[87]!.representative < 5 ∧
    directData.mixedMaps[87]!.signs.size =
      directData.mixedMaps[87]!.pairNumbers.size ∧
    directData.mixedMaps[87]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 87).dimension := by
  exact Codes080Data.mixed_shape_code087

theorem mixed_rows_code087 :
    ∀ i : Fin ((mixedCoordinates directData).gram 87).dimension,
      MixedRowSound directData (87 : Fin 256) i := by
  exact Codes080Data.mixed_rows_code087

theorem holo_map_shape_code088 :
    directData.holoMaps[88]!.representative < 5 ∧
    directData.holoMaps[88]!.signs.size =
      directData.holoMaps[88]!.pairNumbers.size ∧
    directData.holoMaps[88]!.pairNumbers.size =
      ((holoCoordinates directData).gram 88).dimension := by
  exact Codes080Data.holo_shape_code088

theorem holo_rows_code088 :
    ∀ i : Fin ((holoCoordinates directData).gram 88).dimension,
      HoloRowSound directData (88 : Fin 256) i := by
  exact Codes080Data.holo_rows_code088

theorem mixed_map_shape_code088 :
    directData.mixedMaps[88]!.representative < 5 ∧
    directData.mixedMaps[88]!.signs.size =
      directData.mixedMaps[88]!.pairNumbers.size ∧
    directData.mixedMaps[88]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 88).dimension := by
  exact Codes080Data.mixed_shape_code088

theorem mixed_rows_code088 :
    ∀ i : Fin ((mixedCoordinates directData).gram 88).dimension,
      MixedRowSound directData (88 : Fin 256) i := by
  exact Codes080Data.mixed_rows_code088

theorem holo_map_shape_code089 :
    directData.holoMaps[89]!.representative < 5 ∧
    directData.holoMaps[89]!.signs.size =
      directData.holoMaps[89]!.pairNumbers.size ∧
    directData.holoMaps[89]!.pairNumbers.size =
      ((holoCoordinates directData).gram 89).dimension := by
  exact Codes080Data.holo_shape_code089

theorem holo_rows_code089 :
    ∀ i : Fin ((holoCoordinates directData).gram 89).dimension,
      HoloRowSound directData (89 : Fin 256) i := by
  exact Codes080Data.holo_rows_code089

theorem mixed_map_shape_code089 :
    directData.mixedMaps[89]!.representative < 5 ∧
    directData.mixedMaps[89]!.signs.size =
      directData.mixedMaps[89]!.pairNumbers.size ∧
    directData.mixedMaps[89]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 89).dimension := by
  exact Codes080Data.mixed_shape_code089

theorem mixed_rows_code089 :
    ∀ i : Fin ((mixedCoordinates directData).gram 89).dimension,
      MixedRowSound directData (89 : Fin 256) i := by
  exact Codes080Data.mixed_rows_code089

theorem holo_map_shape_code090 :
    directData.holoMaps[90]!.representative < 5 ∧
    directData.holoMaps[90]!.signs.size =
      directData.holoMaps[90]!.pairNumbers.size ∧
    directData.holoMaps[90]!.pairNumbers.size =
      ((holoCoordinates directData).gram 90).dimension := by
  exact Codes080Data.holo_shape_code090

theorem holo_rows_code090 :
    ∀ i : Fin ((holoCoordinates directData).gram 90).dimension,
      HoloRowSound directData (90 : Fin 256) i := by
  exact Codes080Data.holo_rows_code090

theorem mixed_map_shape_code090 :
    directData.mixedMaps[90]!.representative < 5 ∧
    directData.mixedMaps[90]!.signs.size =
      directData.mixedMaps[90]!.pairNumbers.size ∧
    directData.mixedMaps[90]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 90).dimension := by
  exact Codes080Data.mixed_shape_code090

theorem mixed_rows_code090 :
    ∀ i : Fin ((mixedCoordinates directData).gram 90).dimension,
      MixedRowSound directData (90 : Fin 256) i := by
  exact Codes080Data.mixed_rows_code090

theorem holo_map_shape_code091 :
    directData.holoMaps[91]!.representative < 5 ∧
    directData.holoMaps[91]!.signs.size =
      directData.holoMaps[91]!.pairNumbers.size ∧
    directData.holoMaps[91]!.pairNumbers.size =
      ((holoCoordinates directData).gram 91).dimension := by
  exact Codes080Data.holo_shape_code091

theorem holo_rows_code091 :
    ∀ i : Fin ((holoCoordinates directData).gram 91).dimension,
      HoloRowSound directData (91 : Fin 256) i := by
  exact Codes080Data.holo_rows_code091

theorem mixed_map_shape_code091 :
    directData.mixedMaps[91]!.representative < 5 ∧
    directData.mixedMaps[91]!.signs.size =
      directData.mixedMaps[91]!.pairNumbers.size ∧
    directData.mixedMaps[91]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 91).dimension := by
  exact Codes080Data.mixed_shape_code091

theorem mixed_rows_code091 :
    ∀ i : Fin ((mixedCoordinates directData).gram 91).dimension,
      MixedRowSound directData (91 : Fin 256) i := by
  exact Codes080Data.mixed_rows_code091

theorem holo_map_shape_code092 :
    directData.holoMaps[92]!.representative < 5 ∧
    directData.holoMaps[92]!.signs.size =
      directData.holoMaps[92]!.pairNumbers.size ∧
    directData.holoMaps[92]!.pairNumbers.size =
      ((holoCoordinates directData).gram 92).dimension := by
  exact Codes080Data.holo_shape_code092

theorem holo_rows_code092 :
    ∀ i : Fin ((holoCoordinates directData).gram 92).dimension,
      HoloRowSound directData (92 : Fin 256) i := by
  exact Codes080Data.holo_rows_code092

theorem mixed_map_shape_code092 :
    directData.mixedMaps[92]!.representative < 5 ∧
    directData.mixedMaps[92]!.signs.size =
      directData.mixedMaps[92]!.pairNumbers.size ∧
    directData.mixedMaps[92]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 92).dimension := by
  exact Codes080Data.mixed_shape_code092

theorem mixed_rows_code092 :
    ∀ i : Fin ((mixedCoordinates directData).gram 92).dimension,
      MixedRowSound directData (92 : Fin 256) i := by
  exact Codes080Data.mixed_rows_code092

theorem holo_map_shape_code093 :
    directData.holoMaps[93]!.representative < 5 ∧
    directData.holoMaps[93]!.signs.size =
      directData.holoMaps[93]!.pairNumbers.size ∧
    directData.holoMaps[93]!.pairNumbers.size =
      ((holoCoordinates directData).gram 93).dimension := by
  exact Codes080Data.holo_shape_code093

theorem holo_rows_code093 :
    ∀ i : Fin ((holoCoordinates directData).gram 93).dimension,
      HoloRowSound directData (93 : Fin 256) i := by
  exact Codes080Data.holo_rows_code093

theorem mixed_map_shape_code093 :
    directData.mixedMaps[93]!.representative < 5 ∧
    directData.mixedMaps[93]!.signs.size =
      directData.mixedMaps[93]!.pairNumbers.size ∧
    directData.mixedMaps[93]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 93).dimension := by
  exact Codes080Data.mixed_shape_code093

theorem mixed_rows_code093 :
    ∀ i : Fin ((mixedCoordinates directData).gram 93).dimension,
      MixedRowSound directData (93 : Fin 256) i := by
  exact Codes080Data.mixed_rows_code093

theorem holo_map_shape_code094 :
    directData.holoMaps[94]!.representative < 5 ∧
    directData.holoMaps[94]!.signs.size =
      directData.holoMaps[94]!.pairNumbers.size ∧
    directData.holoMaps[94]!.pairNumbers.size =
      ((holoCoordinates directData).gram 94).dimension := by
  exact Codes080Data.holo_shape_code094

theorem holo_rows_code094 :
    ∀ i : Fin ((holoCoordinates directData).gram 94).dimension,
      HoloRowSound directData (94 : Fin 256) i := by
  exact Codes080Data.holo_rows_code094

theorem mixed_map_shape_code094 :
    directData.mixedMaps[94]!.representative < 5 ∧
    directData.mixedMaps[94]!.signs.size =
      directData.mixedMaps[94]!.pairNumbers.size ∧
    directData.mixedMaps[94]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 94).dimension := by
  exact Codes080Data.mixed_shape_code094

theorem mixed_rows_code094 :
    ∀ i : Fin ((mixedCoordinates directData).gram 94).dimension,
      MixedRowSound directData (94 : Fin 256) i := by
  exact Codes080Data.mixed_rows_code094

theorem holo_map_shape_code095 :
    directData.holoMaps[95]!.representative < 5 ∧
    directData.holoMaps[95]!.signs.size =
      directData.holoMaps[95]!.pairNumbers.size ∧
    directData.holoMaps[95]!.pairNumbers.size =
      ((holoCoordinates directData).gram 95).dimension := by
  exact Codes080Data.holo_shape_code095

theorem holo_rows_code095 :
    ∀ i : Fin ((holoCoordinates directData).gram 95).dimension,
      HoloRowSound directData (95 : Fin 256) i := by
  exact Codes080Data.holo_rows_code095

theorem mixed_map_shape_code095 :
    directData.mixedMaps[95]!.representative < 5 ∧
    directData.mixedMaps[95]!.signs.size =
      directData.mixedMaps[95]!.pairNumbers.size ∧
    directData.mixedMaps[95]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 95).dimension := by
  exact Codes080Data.mixed_shape_code095

theorem mixed_rows_code095 :
    ∀ i : Fin ((mixedCoordinates directData).gram 95).dimension,
      MixedRowSound directData (95 : Fin 256) i := by
  exact Codes080Data.mixed_rows_code095

end PauliDirectGramDraft.FiniteBlockCertificates
