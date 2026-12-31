/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes000
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code000 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes000.holo_rows_code000
   digest: Exact holo_rows_code000 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.HoloCode000.Rows040To066
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.MixedCode000.Rows040To066
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.HoloCode001.Rows000To019
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.MixedCode001.Rows000To039
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.HoloCode002.Rows000To019
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.MixedCode002.Rows000To039
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.HoloCode003.Rows000To013
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.MixedCode003.Rows000To027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.HoloCode004.Rows000To019
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.MixedCode004.Rows000To039
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.HoloCode005.Rows000To013
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.MixedCode005.Rows000To027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.HoloCode006.Rows000To013
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.MixedCode006.Rows000To027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.HoloCode007.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.MixedCode007.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.HoloCode008.Rows000To019
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.MixedCode008.Rows000To039
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.HoloCode009.Rows000To013
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.MixedCode009.Rows000To027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.HoloCode010.Rows000To013
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.MixedCode010.Rows000To027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.HoloCode011.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.MixedCode011.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.HoloCode012.Rows000To013
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.MixedCode012.Rows000To027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.HoloCode013.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.MixedCode013.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.HoloCode014.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.MixedCode014.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.HoloCode015.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.MixedCode015.Rows000To005

/- Query-composed finite certificates. Successful kernel acceptance of this replacement is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates

open Quartic Quartic.Generated DirectBlockAssembly

theorem holo_map_shape_code000 :
    directData.holoMaps[0]!.representative < 5 ∧
    directData.holoMaps[0]!.signs.size =
      directData.holoMaps[0]!.pairNumbers.size ∧
    directData.holoMaps[0]!.pairNumbers.size =
      ((holoCoordinates directData).gram 0).dimension := by
  exact Codes000Data.holo_shape_code000

theorem holo_rows_code000 :
    ∀ i : Fin ((holoCoordinates directData).gram 0).dimension,
      HoloRowSound directData (0 : Fin 256) i := by
  exact Codes000Data.holo_rows_code000

theorem mixed_map_shape_code000 :
    directData.mixedMaps[0]!.representative < 5 ∧
    directData.mixedMaps[0]!.signs.size =
      directData.mixedMaps[0]!.pairNumbers.size ∧
    directData.mixedMaps[0]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 0).dimension := by
  exact Codes000Data.mixed_shape_code000

theorem mixed_rows_code000 :
    ∀ i : Fin ((mixedCoordinates directData).gram 0).dimension,
      MixedRowSound directData (0 : Fin 256) i := by
  exact Codes000Data.mixed_rows_code000

theorem holo_map_shape_code001 :
    directData.holoMaps[1]!.representative < 5 ∧
    directData.holoMaps[1]!.signs.size =
      directData.holoMaps[1]!.pairNumbers.size ∧
    directData.holoMaps[1]!.pairNumbers.size =
      ((holoCoordinates directData).gram 1).dimension := by
  exact Codes000Data.holo_shape_code001

theorem holo_rows_code001 :
    ∀ i : Fin ((holoCoordinates directData).gram 1).dimension,
      HoloRowSound directData (1 : Fin 256) i := by
  exact Codes000Data.holo_rows_code001

theorem mixed_map_shape_code001 :
    directData.mixedMaps[1]!.representative < 5 ∧
    directData.mixedMaps[1]!.signs.size =
      directData.mixedMaps[1]!.pairNumbers.size ∧
    directData.mixedMaps[1]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 1).dimension := by
  exact Codes000Data.mixed_shape_code001

theorem mixed_rows_code001 :
    ∀ i : Fin ((mixedCoordinates directData).gram 1).dimension,
      MixedRowSound directData (1 : Fin 256) i := by
  exact Codes000Data.mixed_rows_code001

theorem holo_map_shape_code002 :
    directData.holoMaps[2]!.representative < 5 ∧
    directData.holoMaps[2]!.signs.size =
      directData.holoMaps[2]!.pairNumbers.size ∧
    directData.holoMaps[2]!.pairNumbers.size =
      ((holoCoordinates directData).gram 2).dimension := by
  exact Codes000Data.holo_shape_code002

theorem holo_rows_code002 :
    ∀ i : Fin ((holoCoordinates directData).gram 2).dimension,
      HoloRowSound directData (2 : Fin 256) i := by
  exact Codes000Data.holo_rows_code002

theorem mixed_map_shape_code002 :
    directData.mixedMaps[2]!.representative < 5 ∧
    directData.mixedMaps[2]!.signs.size =
      directData.mixedMaps[2]!.pairNumbers.size ∧
    directData.mixedMaps[2]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 2).dimension := by
  exact Codes000Data.mixed_shape_code002

theorem mixed_rows_code002 :
    ∀ i : Fin ((mixedCoordinates directData).gram 2).dimension,
      MixedRowSound directData (2 : Fin 256) i := by
  exact Codes000Data.mixed_rows_code002

theorem holo_map_shape_code003 :
    directData.holoMaps[3]!.representative < 5 ∧
    directData.holoMaps[3]!.signs.size =
      directData.holoMaps[3]!.pairNumbers.size ∧
    directData.holoMaps[3]!.pairNumbers.size =
      ((holoCoordinates directData).gram 3).dimension := by
  exact Codes000Data.holo_shape_code003

theorem holo_rows_code003 :
    ∀ i : Fin ((holoCoordinates directData).gram 3).dimension,
      HoloRowSound directData (3 : Fin 256) i := by
  exact Codes000Data.holo_rows_code003

theorem mixed_map_shape_code003 :
    directData.mixedMaps[3]!.representative < 5 ∧
    directData.mixedMaps[3]!.signs.size =
      directData.mixedMaps[3]!.pairNumbers.size ∧
    directData.mixedMaps[3]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 3).dimension := by
  exact Codes000Data.mixed_shape_code003

theorem mixed_rows_code003 :
    ∀ i : Fin ((mixedCoordinates directData).gram 3).dimension,
      MixedRowSound directData (3 : Fin 256) i := by
  exact Codes000Data.mixed_rows_code003

theorem holo_map_shape_code004 :
    directData.holoMaps[4]!.representative < 5 ∧
    directData.holoMaps[4]!.signs.size =
      directData.holoMaps[4]!.pairNumbers.size ∧
    directData.holoMaps[4]!.pairNumbers.size =
      ((holoCoordinates directData).gram 4).dimension := by
  exact Codes000Data.holo_shape_code004

theorem holo_rows_code004 :
    ∀ i : Fin ((holoCoordinates directData).gram 4).dimension,
      HoloRowSound directData (4 : Fin 256) i := by
  exact Codes000Data.holo_rows_code004

theorem mixed_map_shape_code004 :
    directData.mixedMaps[4]!.representative < 5 ∧
    directData.mixedMaps[4]!.signs.size =
      directData.mixedMaps[4]!.pairNumbers.size ∧
    directData.mixedMaps[4]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 4).dimension := by
  exact Codes000Data.mixed_shape_code004

theorem mixed_rows_code004 :
    ∀ i : Fin ((mixedCoordinates directData).gram 4).dimension,
      MixedRowSound directData (4 : Fin 256) i := by
  exact Codes000Data.mixed_rows_code004

theorem holo_map_shape_code005 :
    directData.holoMaps[5]!.representative < 5 ∧
    directData.holoMaps[5]!.signs.size =
      directData.holoMaps[5]!.pairNumbers.size ∧
    directData.holoMaps[5]!.pairNumbers.size =
      ((holoCoordinates directData).gram 5).dimension := by
  exact Codes000Data.holo_shape_code005

theorem holo_rows_code005 :
    ∀ i : Fin ((holoCoordinates directData).gram 5).dimension,
      HoloRowSound directData (5 : Fin 256) i := by
  exact Codes000Data.holo_rows_code005

theorem mixed_map_shape_code005 :
    directData.mixedMaps[5]!.representative < 5 ∧
    directData.mixedMaps[5]!.signs.size =
      directData.mixedMaps[5]!.pairNumbers.size ∧
    directData.mixedMaps[5]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 5).dimension := by
  exact Codes000Data.mixed_shape_code005

theorem mixed_rows_code005 :
    ∀ i : Fin ((mixedCoordinates directData).gram 5).dimension,
      MixedRowSound directData (5 : Fin 256) i := by
  exact Codes000Data.mixed_rows_code005

theorem holo_map_shape_code006 :
    directData.holoMaps[6]!.representative < 5 ∧
    directData.holoMaps[6]!.signs.size =
      directData.holoMaps[6]!.pairNumbers.size ∧
    directData.holoMaps[6]!.pairNumbers.size =
      ((holoCoordinates directData).gram 6).dimension := by
  exact Codes000Data.holo_shape_code006

theorem holo_rows_code006 :
    ∀ i : Fin ((holoCoordinates directData).gram 6).dimension,
      HoloRowSound directData (6 : Fin 256) i := by
  exact Codes000Data.holo_rows_code006

theorem mixed_map_shape_code006 :
    directData.mixedMaps[6]!.representative < 5 ∧
    directData.mixedMaps[6]!.signs.size =
      directData.mixedMaps[6]!.pairNumbers.size ∧
    directData.mixedMaps[6]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 6).dimension := by
  exact Codes000Data.mixed_shape_code006

theorem mixed_rows_code006 :
    ∀ i : Fin ((mixedCoordinates directData).gram 6).dimension,
      MixedRowSound directData (6 : Fin 256) i := by
  exact Codes000Data.mixed_rows_code006

theorem holo_map_shape_code007 :
    directData.holoMaps[7]!.representative < 5 ∧
    directData.holoMaps[7]!.signs.size =
      directData.holoMaps[7]!.pairNumbers.size ∧
    directData.holoMaps[7]!.pairNumbers.size =
      ((holoCoordinates directData).gram 7).dimension := by
  exact Codes000Data.holo_shape_code007

theorem holo_rows_code007 :
    ∀ i : Fin ((holoCoordinates directData).gram 7).dimension,
      HoloRowSound directData (7 : Fin 256) i := by
  exact Codes000Data.holo_rows_code007

theorem mixed_map_shape_code007 :
    directData.mixedMaps[7]!.representative < 5 ∧
    directData.mixedMaps[7]!.signs.size =
      directData.mixedMaps[7]!.pairNumbers.size ∧
    directData.mixedMaps[7]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 7).dimension := by
  exact Codes000Data.mixed_shape_code007

theorem mixed_rows_code007 :
    ∀ i : Fin ((mixedCoordinates directData).gram 7).dimension,
      MixedRowSound directData (7 : Fin 256) i := by
  exact Codes000Data.mixed_rows_code007

theorem holo_map_shape_code008 :
    directData.holoMaps[8]!.representative < 5 ∧
    directData.holoMaps[8]!.signs.size =
      directData.holoMaps[8]!.pairNumbers.size ∧
    directData.holoMaps[8]!.pairNumbers.size =
      ((holoCoordinates directData).gram 8).dimension := by
  exact Codes000Data.holo_shape_code008

theorem holo_rows_code008 :
    ∀ i : Fin ((holoCoordinates directData).gram 8).dimension,
      HoloRowSound directData (8 : Fin 256) i := by
  exact Codes000Data.holo_rows_code008

theorem mixed_map_shape_code008 :
    directData.mixedMaps[8]!.representative < 5 ∧
    directData.mixedMaps[8]!.signs.size =
      directData.mixedMaps[8]!.pairNumbers.size ∧
    directData.mixedMaps[8]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 8).dimension := by
  exact Codes000Data.mixed_shape_code008

theorem mixed_rows_code008 :
    ∀ i : Fin ((mixedCoordinates directData).gram 8).dimension,
      MixedRowSound directData (8 : Fin 256) i := by
  exact Codes000Data.mixed_rows_code008

theorem holo_map_shape_code009 :
    directData.holoMaps[9]!.representative < 5 ∧
    directData.holoMaps[9]!.signs.size =
      directData.holoMaps[9]!.pairNumbers.size ∧
    directData.holoMaps[9]!.pairNumbers.size =
      ((holoCoordinates directData).gram 9).dimension := by
  exact Codes000Data.holo_shape_code009

theorem holo_rows_code009 :
    ∀ i : Fin ((holoCoordinates directData).gram 9).dimension,
      HoloRowSound directData (9 : Fin 256) i := by
  exact Codes000Data.holo_rows_code009

theorem mixed_map_shape_code009 :
    directData.mixedMaps[9]!.representative < 5 ∧
    directData.mixedMaps[9]!.signs.size =
      directData.mixedMaps[9]!.pairNumbers.size ∧
    directData.mixedMaps[9]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 9).dimension := by
  exact Codes000Data.mixed_shape_code009

theorem mixed_rows_code009 :
    ∀ i : Fin ((mixedCoordinates directData).gram 9).dimension,
      MixedRowSound directData (9 : Fin 256) i := by
  exact Codes000Data.mixed_rows_code009

theorem holo_map_shape_code010 :
    directData.holoMaps[10]!.representative < 5 ∧
    directData.holoMaps[10]!.signs.size =
      directData.holoMaps[10]!.pairNumbers.size ∧
    directData.holoMaps[10]!.pairNumbers.size =
      ((holoCoordinates directData).gram 10).dimension := by
  exact Codes000Data.holo_shape_code010

theorem holo_rows_code010 :
    ∀ i : Fin ((holoCoordinates directData).gram 10).dimension,
      HoloRowSound directData (10 : Fin 256) i := by
  exact Codes000Data.holo_rows_code010

theorem mixed_map_shape_code010 :
    directData.mixedMaps[10]!.representative < 5 ∧
    directData.mixedMaps[10]!.signs.size =
      directData.mixedMaps[10]!.pairNumbers.size ∧
    directData.mixedMaps[10]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 10).dimension := by
  exact Codes000Data.mixed_shape_code010

theorem mixed_rows_code010 :
    ∀ i : Fin ((mixedCoordinates directData).gram 10).dimension,
      MixedRowSound directData (10 : Fin 256) i := by
  exact Codes000Data.mixed_rows_code010

theorem holo_map_shape_code011 :
    directData.holoMaps[11]!.representative < 5 ∧
    directData.holoMaps[11]!.signs.size =
      directData.holoMaps[11]!.pairNumbers.size ∧
    directData.holoMaps[11]!.pairNumbers.size =
      ((holoCoordinates directData).gram 11).dimension := by
  exact Codes000Data.holo_shape_code011

theorem holo_rows_code011 :
    ∀ i : Fin ((holoCoordinates directData).gram 11).dimension,
      HoloRowSound directData (11 : Fin 256) i := by
  exact Codes000Data.holo_rows_code011

theorem mixed_map_shape_code011 :
    directData.mixedMaps[11]!.representative < 5 ∧
    directData.mixedMaps[11]!.signs.size =
      directData.mixedMaps[11]!.pairNumbers.size ∧
    directData.mixedMaps[11]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 11).dimension := by
  exact Codes000Data.mixed_shape_code011

theorem mixed_rows_code011 :
    ∀ i : Fin ((mixedCoordinates directData).gram 11).dimension,
      MixedRowSound directData (11 : Fin 256) i := by
  exact Codes000Data.mixed_rows_code011

theorem holo_map_shape_code012 :
    directData.holoMaps[12]!.representative < 5 ∧
    directData.holoMaps[12]!.signs.size =
      directData.holoMaps[12]!.pairNumbers.size ∧
    directData.holoMaps[12]!.pairNumbers.size =
      ((holoCoordinates directData).gram 12).dimension := by
  exact Codes000Data.holo_shape_code012

theorem holo_rows_code012 :
    ∀ i : Fin ((holoCoordinates directData).gram 12).dimension,
      HoloRowSound directData (12 : Fin 256) i := by
  exact Codes000Data.holo_rows_code012

theorem mixed_map_shape_code012 :
    directData.mixedMaps[12]!.representative < 5 ∧
    directData.mixedMaps[12]!.signs.size =
      directData.mixedMaps[12]!.pairNumbers.size ∧
    directData.mixedMaps[12]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 12).dimension := by
  exact Codes000Data.mixed_shape_code012

theorem mixed_rows_code012 :
    ∀ i : Fin ((mixedCoordinates directData).gram 12).dimension,
      MixedRowSound directData (12 : Fin 256) i := by
  exact Codes000Data.mixed_rows_code012

theorem holo_map_shape_code013 :
    directData.holoMaps[13]!.representative < 5 ∧
    directData.holoMaps[13]!.signs.size =
      directData.holoMaps[13]!.pairNumbers.size ∧
    directData.holoMaps[13]!.pairNumbers.size =
      ((holoCoordinates directData).gram 13).dimension := by
  exact Codes000Data.holo_shape_code013

theorem holo_rows_code013 :
    ∀ i : Fin ((holoCoordinates directData).gram 13).dimension,
      HoloRowSound directData (13 : Fin 256) i := by
  exact Codes000Data.holo_rows_code013

theorem mixed_map_shape_code013 :
    directData.mixedMaps[13]!.representative < 5 ∧
    directData.mixedMaps[13]!.signs.size =
      directData.mixedMaps[13]!.pairNumbers.size ∧
    directData.mixedMaps[13]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 13).dimension := by
  exact Codes000Data.mixed_shape_code013

theorem mixed_rows_code013 :
    ∀ i : Fin ((mixedCoordinates directData).gram 13).dimension,
      MixedRowSound directData (13 : Fin 256) i := by
  exact Codes000Data.mixed_rows_code013

theorem holo_map_shape_code014 :
    directData.holoMaps[14]!.representative < 5 ∧
    directData.holoMaps[14]!.signs.size =
      directData.holoMaps[14]!.pairNumbers.size ∧
    directData.holoMaps[14]!.pairNumbers.size =
      ((holoCoordinates directData).gram 14).dimension := by
  exact Codes000Data.holo_shape_code014

theorem holo_rows_code014 :
    ∀ i : Fin ((holoCoordinates directData).gram 14).dimension,
      HoloRowSound directData (14 : Fin 256) i := by
  exact Codes000Data.holo_rows_code014

theorem mixed_map_shape_code014 :
    directData.mixedMaps[14]!.representative < 5 ∧
    directData.mixedMaps[14]!.signs.size =
      directData.mixedMaps[14]!.pairNumbers.size ∧
    directData.mixedMaps[14]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 14).dimension := by
  exact Codes000Data.mixed_shape_code014

theorem mixed_rows_code014 :
    ∀ i : Fin ((mixedCoordinates directData).gram 14).dimension,
      MixedRowSound directData (14 : Fin 256) i := by
  exact Codes000Data.mixed_rows_code014

theorem holo_map_shape_code015 :
    directData.holoMaps[15]!.representative < 5 ∧
    directData.holoMaps[15]!.signs.size =
      directData.holoMaps[15]!.pairNumbers.size ∧
    directData.holoMaps[15]!.pairNumbers.size =
      ((holoCoordinates directData).gram 15).dimension := by
  exact Codes000Data.holo_shape_code015

theorem holo_rows_code015 :
    ∀ i : Fin ((holoCoordinates directData).gram 15).dimension,
      HoloRowSound directData (15 : Fin 256) i := by
  exact Codes000Data.holo_rows_code015

theorem mixed_map_shape_code015 :
    directData.mixedMaps[15]!.representative < 5 ∧
    directData.mixedMaps[15]!.signs.size =
      directData.mixedMaps[15]!.pairNumbers.size ∧
    directData.mixedMaps[15]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 15).dimension := by
  exact Codes000Data.mixed_shape_code015

theorem mixed_rows_code015 :
    ∀ i : Fin ((mixedCoordinates directData).gram 15).dimension,
      MixedRowSound directData (15 : Fin 256) i := by
  exact Codes000Data.mixed_rows_code015


end PauliDirectGramDraft.FiniteBlockCertificates
