/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/DirectQuarticData
   generality: I
   mirror-B: none(waiver:Internal DirectQuarticData definitions or conditional support imported on the Consumer proof path; no independent exposition claim.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: none
   digest: Definitions abbreviations or existing import and local instance scope only; no authored public numerical certificate theorem. -/

import Mathlib.Data.Rat.Defs
import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic

/- Computable finite carrier for the direct bidegree-(2,2) identity.
No classical choice, matrix positivity, group, or PPT semantics occur here. -/

namespace PauliDirectGramDraft.Quartic

abbrev CoeffIndex := Fin 67

/-- Barred and unbarred pairs are always stored in this sorted convention. -/
abbrev Pair := {p : CoeffIndex × CoeffIndex // p.1 ≤ p.2}

def sortPair (a b : CoeffIndex) : Pair :=
  if h : a ≤ b then ⟨(a,b),h⟩ else ⟨(b,a),Nat.le_of_lt (Nat.lt_of_not_ge h)⟩

def pairPerms (p : Pair) : List (CoeffIndex × CoeffIndex) :=
  if p.val.1 = p.val.2 then [p.val] else [p.val,(p.val.2,p.val.1)]

def pairMultiplicity (p : Pair) : Nat :=
  if p.val.1 = p.val.2 then 1 else 2

/-- This index is exactly lexicographic enumeration `a=0..66,c=a..66`. -/
def pairNumber (p : Pair) : Nat :=
  let a := p.val.1.val
  let c := p.val.2.val
  a * 67 - a * (a - 1) / 2 + (c - a)

def orderedPairNumber (a b : CoeffIndex) : Nat := a.val * 67 + b.val

structure PauliWord where
  letters : Array Nat
  xMask : Nat
  zMask : Nat
  deriving Inhabited, Repr

def pauliCode (w : PauliWord) : Nat := w.xMask + 16 * w.zMask

def xorCode (u v : PauliWord) : Nat :=
  Nat.xor u.xMask v.xMask + 16 * Nat.xor u.zMask v.zMask

structure ExactGram where
  dimension : Nat
  denominator : Nat
  numerators : Array Int
  deriving Inhabited, Repr

def ExactGram.entry (g : ExactGram) (i j : Nat) : ℚ :=
  (g.numerators[i * g.dimension + j]! : ℚ) / (g.denominator : ℚ)

/-- A signed local row index in a representative Gram. -/
structure SignedLocation where
  localIndex : Nat
  sign : Int
  deriving Inhabited, Repr

/-- One XOR block. Global pair numbers occur in representative row order. -/
structure BlockMap where
  representative : Nat
  pairNumbers : Array Nat
  signs : Array Int
  deriving Inhabited, Repr

structure DirectQuarticRaw where
  words : Array PauliWord
  holoGrams : Array ExactGram
  mixedGrams : Array ExactGram
  holoMaps : Array BlockMap
  mixedMaps : Array BlockMap
  holoLocations : Array SignedLocation
  mixedLocations : Array SignedLocation
  sortedPairs : Array (Nat × Nat)
  holoPairsByXor : Array (Array Nat)
  deriving Inhabited, Repr

def DirectQuarticRaw.word (D : DirectQuarticRaw) (a : CoeffIndex) : PauliWord :=
  D.words[a.val]!

def DirectQuarticRaw.pairXor (D : DirectQuarticRaw) (p : Pair) : Nat :=
  xorCode (D.word p.val.1) (D.word p.val.2)

def DirectQuarticRaw.orderedXor (D : DirectQuarticRaw) (a b : CoeffIndex) : Nat :=
  xorCode (D.word a) (D.word b)

/-- Full rational holomorphic Gram lookup; returns literal0 off XOR support. -/
def DirectQuarticRaw.H (D : DirectQuarticRaw) (p q : Pair) : ℚ :=
  if D.pairXor p = D.pairXor q then
    let code := D.pairXor p
    let mp := D.holoMaps[code]!
    let lp := D.holoLocations[pairNumber p]!
    let lq := D.holoLocations[pairNumber q]!
    ((lp.sign * lq.sign : Int) : ℚ) *
      (D.holoGrams[mp.representative]!).entry lp.localIndex lq.localIndex
  else 0

/-- Full rational mixed Gram lookup in ordered pair coordinates. -/
def DirectQuarticRaw.K (D : DirectQuarticRaw)
    (a c b d : CoeffIndex) : ℚ :=
  if D.orderedXor a c = D.orderedXor b d then
    let code := D.orderedXor a c
    let mp := D.mixedMaps[code]!
    let lp := D.mixedLocations[orderedPairNumber a c]!
    let lq := D.mixedLocations[orderedPairNumber b d]!
    ((lp.sign * lq.sign : Int) : ℚ) *
      (D.mixedGrams[mp.representative]!).entry lp.localIndex lq.localIndex
  else 0

structure GaussianInt where
  re : Int
  im : Int
  deriving DecidableEq, Inhabited, Repr

def GaussianInt.add (z w : GaussianInt) : GaussianInt :=
  ⟨z.re+w.re,z.im+w.im⟩

def GaussianInt.zero : GaussianInt := ⟨0,0⟩

/-- Product label and phase exponent `i^exponent` for actual I/X/Y/Z.
The order `Y01=-i,Y10=i` is encoded by XY=iZ and YX=-iZ. -/
def letterProduct (a b : Nat) : Nat :=
  (#[0,1,2,3, 1,0,3,2, 2,3,0,1, 3,2,1,0] : Array Nat)[4*a+b]!

def letterPhase (a b : Nat) : Nat :=
  (#[0,0,0,0, 0,0,1,3, 0,3,0,1, 0,1,3,0] : Array Nat)[4*a+b]!

def phaseAsGaussian (e : Nat) : GaussianInt :=
  (#[⟨1,0⟩,⟨0,1⟩,⟨-1,0⟩,⟨0,-1⟩] : Array GaussianInt)[e % 4]!

/-- A single site's four-letter product: output phase and Pauli letter. -/
def letterFour (a b c d : Nat) : Nat × Nat :=
  let ab := letterProduct a b
  let abc := letterProduct ab c
  ((letterPhase a b + letterPhase ab c + letterPhase abc d) % 4,
    letterProduct abc d)

/-- Exact phase/trace interface for quality's native actual-Pauli proof.
This computes normalized trace as Gaussian integers; no Float is used.
The separate bridge must prove it equals `trace(Pa Pb Pc Pd)/16`. -/
def DirectQuarticRaw.phaseTrace4 (D : DirectQuarticRaw)
    (a b c d : CoeffIndex) : GaussianInt :=
  let wa := D.word a
  let wb := D.word b
  let wc := D.word c
  let wd := D.word d
  let t0 := letterFour wa.letters[0]! wb.letters[0]! wc.letters[0]! wd.letters[0]!
  let t1 := letterFour wa.letters[1]! wb.letters[1]! wc.letters[1]! wd.letters[1]!
  let t2 := letterFour wa.letters[2]! wb.letters[2]! wc.letters[2]! wd.letters[2]!
  let t3 := letterFour wa.letters[3]! wb.letters[3]! wc.letters[3]! wd.letters[3]!
  if t0.2 = 0 ∧ t1.2 = 0 ∧ t2.2 = 0 ∧ t3.2 = 0 then
    phaseAsGaussian (t0.1+t1.1+t2.1+t3.1)
  else GaussianInt.zero

def DirectQuarticRaw.quarticCoefficient (D : DirectQuarticRaw) (p q : Pair) : GaussianInt :=
  ((pairPerms p).flatMap fun ac => (pairPerms q).map fun bd =>
      D.phaseTrace4 ac.1 bd.1 ac.2 bd.2).foldl GaussianInt.add GaussianInt.zero

def DirectQuarticRaw.normCoefficient (_D : DirectQuarticRaw) (p q : Pair) : ℚ :=
  if p = q then 8 * (pairMultiplicity p : ℚ) else 0

/-- Mixed coefficient index reversal is intentional:
`conj(w_(aa,bb))*w_(dd,cc)` has barred(aa,cc), unbarred(bb,dd). -/
def DirectQuarticRaw.gramCoefficient (D : DirectQuarticRaw) (p q : Pair) : ℚ :=
  D.H p q +
    (((pairPerms p).flatMap fun ac => (pairPerms q).map fun bd =>
      D.K ac.1 bd.1 bd.2 ac.2).sum)

def DirectQuarticRaw.CoefficientIdentity (D : DirectQuarticRaw) (p q : Pair) : Prop :=
  (D.quarticCoefficient p q).im = 0 ∧
    D.normCoefficient p q - ((D.quarticCoefficient p q).re : ℚ) =
      D.gramCoefficient p q

instance (D : DirectQuarticRaw) (p q : Pair) : Decidable (D.CoefficientIdentity p q) := by
  unfold DirectQuarticRaw.CoefficientIdentity
  infer_instance

/-- Optional decoded pair lookup. Invalid/missing literal rows return none
rather than fabricating a sorted-pair proof. -/
def DirectQuarticRaw.decodePair (D : DirectQuarticRaw) (k : Nat) : Option Pair :=
  if hk : k < D.sortedPairs.size then
    let p := D.sortedPairs[k]
    if ha : p.1 < 67 then
      if hb : p.2 < 67 then
        if hab : p.1 ≤ p.2 then some ⟨(⟨p.1,ha⟩,⟨p.2,hb⟩),hab⟩ else none
      else none
    else none
  else none

def letterX (p : Nat) : Nat := if p = 1 ∨ p = 2 then 1 else 0
def letterZ (p : Nat) : Nat := if p = 2 ∨ p = 3 then 1 else 0

def PauliWord.computedX (w : PauliWord) : Nat :=
  letterX w.letters[0]! + 2*letterX w.letters[1]! +
    4*letterX w.letters[2]! + 8*letterX w.letters[3]!

def PauliWord.computedZ (w : PauliWord) : Nat :=
  letterZ w.letters[0]! + 2*letterZ w.letters[1]! +
    4*letterZ w.letters[2]! + 8*letterZ w.letters[3]!

/-- Finite phase/XOR metadata requirements, to be consumed by the actual
Pauli word bridge rather than silently assuming the two encodings agree. -/
def PauliWord.Valid (w : PauliWord) : Prop :=
  w.letters.size = 4 ∧ (∀ i : Fin 4, w.letters[i.val]! < 4) ∧
    w.xMask = w.computedX ∧ w.zMask = w.computedZ ∧
    w.xMask < 16 ∧ w.zMask < 16

instance (w : PauliWord) : Decidable w.Valid := by
  unfold PauliWord.Valid
  infer_instance

/-- Concrete local multiplication table sanity checks are small kernel
decisions; matching them to native Pauli multiplication is quality's bridge. -/
def LocalPhaseTablesValid : Prop :=
  (∀ a b : Fin 4, letterProduct a.val b.val < 4 ∧ letterPhase a.val b.val < 4) ∧
    letterProduct 1 2 = 3 ∧ letterPhase 1 2 = 1 ∧
    letterProduct 2 1 = 3 ∧ letterPhase 2 1 = 3

instance : Decidable LocalPhaseTablesValid := by
  unfold LocalPhaseTablesValid
  infer_instance

end PauliDirectGramDraft.Quartic
