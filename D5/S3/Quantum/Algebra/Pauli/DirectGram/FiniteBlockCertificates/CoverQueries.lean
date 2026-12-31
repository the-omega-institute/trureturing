/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/CoverQueries
   generality: I
   mirror-B: none(waiver:Internal FiniteBlockCertificates/CoverQueries definitions or conditional support imported on the Consumer proof path; no independent exposition claim.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: none
   digest: Parameterized definitions and conditional proof composition; no fixed numerical certificate is asserted by this source role. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Common
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.Common

/-! Query decomposition for exact inverse-map coverage certificates. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates

open Quartic DirectBlockAssembly

theorem location_index_of_list_query (xs : Array SignedLocation) (n i : Nat)
    (h : (xs.toList[n]?).map SignedLocation.localIndex = some i) :
    (xs[n]!).localIndex = i := by
  have hq : (xs[n]?).map SignedLocation.localIndex = some i := by
    rwa [← Array.getElem?_toList]
  cases he : xs[n]? with
  | none =>
    simp only [he, Option.map_none] at hq
    cases hq
  | some v =>
    simpa only [getElem!_def, he, Option.map_some, Option.some.injEq] using hq

theorem mixed_cover_of_queries (D : DirectQuarticRaw)
    (p : CoeffIndex × CoeffIndex) (code rep idx dim num : Nat)
    (hcode : D.orderedXor p.1 p.2 = code)
    (hloc : (D.mixedLocations[orderedPairNumber p.1 p.2]!).localIndex = idx)
    (hrep : D.mixedMaps[code]!.representative = rep)
    (hdim : D.mixedGrams[rep]!.dimension = dim)
    (hrow : D.mixedMaps[code]!.pairNumbers[idx]! = num)
    (hk : code < 256) (hi : idx < dim)
    (hn : orderedPairNumber p.1 p.2 < 4489)
    (hback : (Fin.ofNat 67 (num / 67), Fin.ofNat 67 (num % 67)) = p) :
    checkMixedCover D p = true := by
  unfold checkMixedCover
  dsimp only [mixedCoordinates]
  simp only [hcode, hloc, hrep, hdim, dif_pos hk, dif_pos hi]
  apply decide_eq_true
  exact ⟨hn, by simpa only [hrow] using hback⟩

theorem holo_cover_of_queries (D : DirectQuarticRaw) (p : Pair)
    (code rep idx dim num : Nat)
    (hcode : D.pairXor p = code)
    (hloc : (D.holoLocations[pairNumber p]!).localIndex = idx)
    (hrep : D.holoMaps[code]!.representative = rep)
    (hdim : D.holoGrams[rep]!.dimension = dim)
    (hrow : D.holoMaps[code]!.pairNumbers[idx]! = num)
    (hnum : pairNumber p = num) (hdecode : D.decodePair num = some p)
    (hk : code < 256) (hi : idx < dim) (hn : num < 2278) :
    checkHoloCover D p = true := by
  unfold checkHoloCover
  dsimp only [holoCoordinates]
  simp only [hcode, hloc, hrep, hdim, dif_pos hk, dif_pos hi]
  apply decide_eq_true
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hnum] using hn
  · simpa only [hnum] using hdecode
  · simp only [hrow, hdecode, Option.getD_some]

end PauliDirectGramDraft.FiniteBlockCertificates
