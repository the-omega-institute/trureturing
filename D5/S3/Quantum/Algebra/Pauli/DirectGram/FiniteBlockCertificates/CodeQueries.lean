/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/CodeQueries
   generality: I
   mirror-B: none(waiver:Internal FiniteBlockCertificates/CodeQueries definitions or conditional support imported on the Consumer proof path; no independent exposition claim.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: none
   digest: Parameterized definitions and conditional proof composition; no fixed numerical certificate is asserted by this source role. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.DirectBlockAssembly
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.Common

/-! Bounded query/composition proposal. No successful kernel build is claimed. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.CodeQueries

open Quartic DirectBlockAssembly
open Quartic.Generated.FiniteRowCertificates

/-- Query one scalar projection without requiring equality on the whole structure. -/
theorem projection_of_list_query {α β : Type*} [Inhabited α]
    (xs : Array α) (n : Nat) (f : α → β) (v : β)
    (h : (xs.toList[n]?).map f = some v) : f xs[n]! = v := by
  cases hq : xs.toList[n]? with
  | none =>
    have hfalse : (none : Option β) = some v := by
      simpa only [hq, Option.map_none] using h
    cases hfalse
  | some a =>
    have ha : xs[n]! = a := row_array_entry_of_list_query xs n a hq
    rw [ha]
    exact Option.some.inj (by simpa only [hq, Option.map_some] using h)

theorem location_of_list_projection_queries (xs : Array SignedLocation)
    (n i : Nat) (sg : Int)
    (hi : (xs.toList[n]?).map SignedLocation.localIndex = some i)
    (hs : (xs.toList[n]?).map SignedLocation.sign = some sg) :
    xs[n]! = ⟨i, sg⟩ := by
  have hindex := projection_of_list_query xs n SignedLocation.localIndex i hi
  have hsign := projection_of_list_query xs n SignedLocation.sign sg hs
  cases he : xs[n]! with
  | mk j t =>
    have hj : j = i := by simpa only [he] using hindex
    have ht : t = sg := by simpa only [he] using hsign
    cases hj
    cases ht
    rfl

theorem holo_dimension_of_queries (D : DirectQuarticRaw) (code rep dim : Nat)
    (hm : D.holoMaps[code]!.representative = rep)
    (hd : D.holoGrams[rep]!.dimension = dim) :
    ((holoCoordinates D).gram code).dimension = dim := by
  change D.holoGrams[D.holoMaps[code]!.representative]!.dimension = dim
  rw [hm]
  exact hd

theorem mixed_dimension_of_queries (D : DirectQuarticRaw) (code rep dim : Nat)
    (hm : D.mixedMaps[code]!.representative = rep)
    (hd : D.mixedGrams[rep]!.dimension = dim) :
    ((mixedCoordinates D).gram code).dimension = dim := by
  change D.mixedGrams[D.mixedMaps[code]!.representative]!.dimension = dim
  rw [hm]
  exact hd

theorem holo_shape_of_queries (D : DirectQuarticRaw) (code rep dim : Nat)
    (hm : D.holoMaps[code]!.representative = rep) (hr : rep < 5)
    (hs : D.holoMaps[code]!.signs.size = dim)
    (hp : D.holoMaps[code]!.pairNumbers.size = dim)
    (hd : D.holoGrams[rep]!.dimension = dim) :
    D.holoMaps[code]!.representative < 5 ∧
      D.holoMaps[code]!.signs.size = D.holoMaps[code]!.pairNumbers.size ∧
      D.holoMaps[code]!.pairNumbers.size = ((holoCoordinates D).gram code).dimension := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hm]
    exact hr
  · rw [hs, hp]
  · rw [hp, holo_dimension_of_queries D code rep dim hm hd]

theorem mixed_shape_of_queries (D : DirectQuarticRaw) (code rep dim : Nat)
    (hm : D.mixedMaps[code]!.representative = rep) (hr : rep < 5)
    (hs : D.mixedMaps[code]!.signs.size = dim)
    (hp : D.mixedMaps[code]!.pairNumbers.size = dim)
    (hd : D.mixedGrams[rep]!.dimension = dim) :
    D.mixedMaps[code]!.representative < 5 ∧
      D.mixedMaps[code]!.signs.size = D.mixedMaps[code]!.pairNumbers.size ∧
      D.mixedMaps[code]!.pairNumbers.size = ((mixedCoordinates D).gram code).dimension := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hm]
    exact hr
  · rw [hs, hp]
  · rw [hp, mixed_dimension_of_queries D code rep dim hm hd]

/-- Nat row labels avoid reducing a literal-dependent Fin dimension during elaboration. -/
def HoloNaturalRow (D : DirectQuarticRaw) (k : Fin 256) (i : Nat) : Prop :=
  ∀ hi : i < ((holoCoordinates D).gram k.val).dimension,
    HoloRowSound D k ⟨i, hi⟩

def MixedNaturalRow (D : DirectQuarticRaw) (k : Fin 256) (i : Nat) : Prop :=
  ∀ hi : i < ((mixedCoordinates D).gram k.val).dimension,
    MixedRowSound D k ⟨i, hi⟩

theorem holo_natural_row_of_queries (D : DirectQuarticRaw) (k : Fin 256)
    (i num : Nat) (p : Pair) (sg : Int)
    (hpair : D.holoMaps[k.val]!.pairNumbers[i]! = num)
    (hdecode : D.decodePair num = some p) (hnumber : pairNumber p = num)
    (hbound : num < 2278) (hcode : D.pairXor p = k.val)
    (hloc : D.holoLocations[num]! = ⟨i, sg⟩)
    (hsign : D.holoMaps[k.val]!.signs[i]! = sg)
    (hunit : sg = 1 ∨ sg = -1) : HoloNaturalRow D k i := by
  intro hi
  let j : Fin ((holoCoordinates D).gram k.val).dimension := ⟨i, hi⟩
  have hrow : (holoCoordinates D).row k j = p := by
    change (D.decodePair D.holoMaps[k.val]!.pairNumbers[i]!).getD _ = p
    rw [hpair, hdecode]
    rfl
  have hposition : ((holoCoordinates D).location p).localIndex = i := by
    change (D.holoLocations[pairNumber p]!).localIndex = i
    rw [hnumber, hloc]
  have hlocationSign : ((holoCoordinates D).location p).sign =
      (holoCoordinates D).sign k j := by
    change (D.holoLocations[pairNumber p]!).sign = D.holoMaps[k.val]!.signs[i]!
    rw [hnumber, hloc, hsign]
  have hsignUnit : (holoCoordinates D).sign k j = 1 ∨
      (holoCoordinates D).sign k j = -1 := by
    change D.holoMaps[k.val]!.signs[i]! = 1 ∨ D.holoMaps[k.val]!.signs[i]! = -1
    rw [hsign]
    exact hunit
  have hbody : D.decodePair num = some p ∧ pairNumber p = num ∧
      pairNumber p < 2278 ∧ (holoCoordinates D).code p = k.val ∧
      ((holoCoordinates D).location p).localIndex = i ∧
      ((holoCoordinates D).location p).sign = (holoCoordinates D).sign k j ∧
      ((holoCoordinates D).sign k j = 1 ∨ (holoCoordinates D).sign k j = -1) :=
    ⟨hdecode, hnumber, by simpa only [hnumber] using hbound,
      hcode, hposition, hlocationSign, hsignUnit⟩
  have hj : j.val = i := rfl
  change HoloRowSound D k j
  simpa only [HoloRowSound, hrow, hj, hpair] using hbody

theorem mixed_natural_row_of_queries (D : DirectQuarticRaw) (k : Fin 256)
    (i num : Nat) (p : CoeffIndex × CoeffIndex) (sg : Int)
    (hpair : D.mixedMaps[k.val]!.pairNumbers[i]! = num)
    (hdecode : (Fin.ofNat 67 (num / 67), Fin.ofNat 67 (num % 67)) = p)
    (hnumber : orderedPairNumber p.1 p.2 = num) (hbound : num < 4489)
    (hcode : D.orderedXor p.1 p.2 = k.val)
    (hloc : D.mixedLocations[num]! = ⟨i, sg⟩)
    (hsign : D.mixedMaps[k.val]!.signs[i]! = sg)
    (hunit : sg = 1 ∨ sg = -1) : MixedNaturalRow D k i := by
  intro hi
  let j : Fin ((mixedCoordinates D).gram k.val).dimension := ⟨i, hi⟩
  have hrow : (mixedCoordinates D).row k j = p := by
    change (Fin.ofNat 67 (D.mixedMaps[k.val]!.pairNumbers[i]! / 67),
      Fin.ofNat 67 (D.mixedMaps[k.val]!.pairNumbers[i]! % 67)) = p
    rw [hpair]
    exact hdecode
  have hposition : ((mixedCoordinates D).location p).localIndex = i := by
    change (D.mixedLocations[orderedPairNumber p.1 p.2]!).localIndex = i
    rw [hnumber, hloc]
  have hlocationSign : ((mixedCoordinates D).location p).sign =
      (mixedCoordinates D).sign k j := by
    change (D.mixedLocations[orderedPairNumber p.1 p.2]!).sign =
      D.mixedMaps[k.val]!.signs[i]!
    rw [hnumber, hloc, hsign]
  have hsignUnit : (mixedCoordinates D).sign k j = 1 ∨
      (mixedCoordinates D).sign k j = -1 := by
    change D.mixedMaps[k.val]!.signs[i]! = 1 ∨ D.mixedMaps[k.val]!.signs[i]! = -1
    rw [hsign]
    exact hunit
  have hbody : orderedPairNumber p.1 p.2 = num ∧ orderedPairNumber p.1 p.2 < 4489 ∧
      (mixedCoordinates D).code p = k.val ∧
      ((mixedCoordinates D).location p).localIndex = i ∧
      ((mixedCoordinates D).location p).sign = (mixedCoordinates D).sign k j ∧
      ((mixedCoordinates D).sign k j = 1 ∨ (mixedCoordinates D).sign k j = -1) :=
    ⟨hnumber, by simpa only [hnumber] using hbound,
      hcode, hposition, hlocationSign, hsignUnit⟩
  have hj : j.val = i := rfl
  change MixedRowSound D k j
  simpa only [MixedRowSound, hrow, hj, hpair] using hbody

theorem holo_rows_of_natural (D : DirectQuarticRaw) (k : Fin 256) (dim : Nat)
    (hd : ((holoCoordinates D).gram k.val).dimension = dim)
    (hrows : ∀ j : Fin dim, HoloNaturalRow D k j.val) :
    ∀ i : Fin ((holoCoordinates D).gram k.val).dimension, HoloRowSound D k i := by
  intro i
  have hi : i.val < dim := by
    rw [← hd]
    exact i.isLt
  exact hrows ⟨i.val, hi⟩ i.isLt

theorem mixed_rows_of_natural (D : DirectQuarticRaw) (k : Fin 256) (dim : Nat)
    (hd : ((mixedCoordinates D).gram k.val).dimension = dim)
    (hrows : ∀ j : Fin dim, MixedNaturalRow D k j.val) :
    ∀ i : Fin ((mixedCoordinates D).gram k.val).dimension, MixedRowSound D k i := by
  intro i
  have hi : i.val < dim := by
    rw [← hd]
    exact i.isLt
  exact hrows ⟨i.val, hi⟩ i.isLt

end PauliDirectGramDraft.FiniteBlockCertificates.CodeQueries
