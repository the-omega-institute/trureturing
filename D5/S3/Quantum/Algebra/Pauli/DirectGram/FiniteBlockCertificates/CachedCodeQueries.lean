/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/CachedCodeQueries
   generality: I
   mirror-B: none(waiver:Internal FiniteBlockCertificates/CachedCodeQueries definitions or conditional support imported on the Consumer proof path; no independent exposition claim.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: none
   digest: Parameterized definitions and conditional proof composition; no fixed numerical certificate is asserted by this source role. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.CachedCodeQueries

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates

/-- Cache the fields with decidable equality, without equality on BlockMap. -/
theorem map_representative_of_tuple (m : BlockMap) (rep : Nat)
    (numbers : Array Nat) (signs : Array Int)
    (h : (m.representative,m.pairNumbers,m.signs) = (rep,numbers,signs)) :
    m.representative = rep := congrArg Prod.fst h

theorem map_numbers_of_tuple (m : BlockMap) (rep : Nat)
    (numbers : Array Nat) (signs : Array Int)
    (h : (m.representative,m.pairNumbers,m.signs) = (rep,numbers,signs)) :
    m.pairNumbers = numbers := congrArg (fun p => p.2.1) h

theorem map_signs_of_tuple (m : BlockMap) (rep : Nat)
    (numbers : Array Nat) (signs : Array Int)
    (h : (m.representative,m.pairNumbers,m.signs) = (rep,numbers,signs)) :
    m.signs = signs := congrArg (fun p => p.2.2) h

/-- One optional tuple query retains both fields of the supplied location. -/
theorem location_of_tuple_query (xs : Array SignedLocation) (n i : Nat) (sg : Int)
    (h : (xs.toList[n]?).map (fun l => (l.localIndex,l.sign)) = some (i,sg)) :
    xs[n]! = ⟨i,sg⟩ := by
  have hp := projection_of_list_query xs n (fun l => (l.localIndex,l.sign)) (i,sg) h
  have hi : (xs[n]!).localIndex = i := congrArg Prod.fst hp
  have hs : (xs[n]!).sign = sg := congrArg Prod.snd hp
  cases he : xs[n]! with
  | mk j t =>
    have hj : j = i := by simpa only [he] using hi
    have ht : t = sg := by simpa only [he] using hs
    cases hj
    cases ht
    rfl

def wordMasks (D : DirectQuarticRaw) (a : CoeffIndex) : Nat × Nat :=
  ((D.word a).xMask,(D.word a).zMask)

theorem word_masks_of_tuple_query (D : DirectQuarticRaw) (a : CoeffIndex) (x z : Nat)
    (h : (D.words.toList[a.val]?).map (fun w => (w.xMask,w.zMask)) = some (x,z)) :
    wordMasks D a = (x,z) :=
  projection_of_list_query D.words a.val (fun w => (w.xMask,w.zMask)) (x,z) h

/-- Reduce XOR arithmetic only after reusing the actual word-mask facts. -/
theorem ordered_xor_of_masks (D : DirectQuarticRaw) (a b : CoeffIndex)
    (x₁ z₁ x₂ z₂ code : Nat)
    (ha : wordMasks D a = (x₁,z₁)) (hb : wordMasks D b = (x₂,z₂))
    (hc : Nat.xor x₁ x₂ + 16 * Nat.xor z₁ z₂ = code) :
    D.orderedXor a b = code := by
  have hax : (D.word a).xMask = x₁ := congrArg Prod.fst ha
  have haz : (D.word a).zMask = z₁ := congrArg Prod.snd ha
  have hbx : (D.word b).xMask = x₂ := congrArg Prod.fst hb
  have hbz : (D.word b).zMask = z₂ := congrArg Prod.snd hb
  change Nat.xor (D.word a).xMask (D.word b).xMask +
    16 * Nat.xor (D.word a).zMask (D.word b).zMask = code
  rw [hax,haz,hbx,hbz]
  exact hc

theorem holo_xor_of_masks (D : DirectQuarticRaw) (p : Pair)
    (x₁ z₁ x₂ z₂ code : Nat)
    (ha : wordMasks D p.val.1 = (x₁,z₁)) (hb : wordMasks D p.val.2 = (x₂,z₂))
    (hc : Nat.xor x₁ x₂ + 16 * Nat.xor z₁ z₂ = code) : D.pairXor p = code :=
  ordered_xor_of_masks D p.val.1 p.val.2 x₁ z₁ x₂ z₂ code ha hb hc

theorem mixed_xor_of_masks (D : DirectQuarticRaw) (p : CoeffIndex × CoeffIndex)
    (x₁ z₁ x₂ z₂ code : Nat)
    (ha : wordMasks D p.1 = (x₁,z₁)) (hb : wordMasks D p.2 = (x₂,z₂))
    (hc : Nat.xor x₁ x₂ + 16 * Nat.xor z₁ z₂ = code) : D.orderedXor p.1 p.2 = code :=
  ordered_xor_of_masks D p.1 p.2 x₁ z₁ x₂ z₂ code ha hb hc

end PauliDirectGramDraft.FiniteBlockCertificates.CachedCodeQueries
