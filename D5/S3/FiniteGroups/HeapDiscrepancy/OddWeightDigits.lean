/- GID: D5/S3/FiniteGroups/HeapDiscrepancy/OddWeightDigits
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/HeapDiscrepancy/OddWeightDigits
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Multiplying the binary digit weights by odd numbers and adding an offset changes neither which triples of words respect the digitwise heap operation nor how often a sample does. -/

module
prelude
public import OmegaMath.Combinatorics.WeightedDigits

/-! Binary words read with the weights `2^i (2 a i + 1)`.

A word consists of a table `u` of low digits and a highest digit `b`. For a width `m`, integer
multipliers `a`, an offset `c` and a Boolean function `f` of the low digits, the word is read as

`c + Σ (i < m) 2^i (2 a i + 1) u i + 2^m (b xor f u)`,

written `switchValue m a c f`. The low digits at the positions `m` and above do not enter the sum.
A function of the first `m` digits is a function of the table that ignores the other digits, so it
may serve as `f`. The digitwise operation is `x xor y xor z`, written `liftHeap x y z`.
`SwitchAgrees m a c f x y z` says that `2^(m + 1)` divides the difference between the sum of the
values of `x` and `z` and the sum of the values of `y` and `x xor y xor z`.

The theorems apply proofs from `Omega.WeightedDigits` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.FiniteGroups.HeapDiscrepancy.OddWeightDigits

open Omega
open Omega.WeightedDigits (LiftWord SwitchAgrees switchTest switchScore)

/-- For any integer multipliers `a`, any offset `c` and any Boolean function `f` of the low digits,
the reading with the weights `2^i (2 a i + 1)` respects the digitwise heap operation modulo
`2^(m + 1)` at exactly the triples at which the reading with the weights `2^i` and without an offset
does. The width `m` may be zero. -/
theorem agreement_iff (m : Omega.Nat) (a : Omega.Nat → Omega.Int) (c : Omega.Int)
    (f : (Omega.Nat → Omega.Bool) → Omega.Bool) (x y z : LiftWord) :
    Omega.Iff (SwitchAgrees m a c f x y z)
      (SwitchAgrees m (fun _ => Omega.Int.zero) Omega.Int.zero f x y z) :=
  WeightedDigits.switch_agrees_iff m a c f x y z

/-- The number of agreements in a sample. A Boolean test decides at each triple whether the reading
respects the digitwise heap operation, and `switchScore` counts the entries of a list of triples
that pass the test. For every list, the empty one included, the count is the same for the weights
`2^i (2 a i + 1)` with an offset as for the weights `2^i` without one. A triple that occurs more
than once in the list is counted as often as it occurs. -/
theorem score_eq (m : Omega.Nat) (a : Omega.Nat → Omega.Int) (c : Omega.Int)
    (f : (Omega.Nat → Omega.Bool) → Omega.Bool) :
    Omega.And
      (∀ x y z : LiftWord,
        Omega.Iff (Omega.Eq (switchTest m a c f (Omega.Prod.mk x (Omega.Prod.mk y z)))
          Omega.Bool.true) (SwitchAgrees m a c f x y z))
      (∀ sample : Omega.List (Omega.Prod LiftWord (Omega.Prod LiftWord LiftWord)),
        Omega.Eq (switchScore m a c f sample)
          (switchScore m (fun _ => Omega.Int.zero) Omega.Int.zero f sample)) :=
  Omega.And.intro (fun x y z => WeightedDigits.switchTest_iff m a c f
      (Omega.Prod.mk x (Omega.Prod.mk y z)))
    (WeightedDigits.switchScore_eq m a c f)

end D5.S3.FiniteGroups.HeapDiscrepancy.OddWeightDigits
