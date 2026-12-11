/- GID: D5/S3/Arith/FiniteFields/ProjectiveSidon17
   generality: I
   mirror-B: D5/B/S3/Arith/FiniteFields/ProjectiveSidon17
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.Field.ZMod, mathlib/module/Mathlib.Data.Finset.Powerset]
   utility: kind=checker; basis=terminal=gid:D5/S3/Arith/FiniteFields/ProjectiveSidon17.result; instance=D5/S3/Arith/FiniteFields/ProjectiveSidon17.certificate_valid; result=D5/S3/Arith/FiniteFields/ProjectiveSidon17.result
   digest: The largest projective 2-Sidon set over the field with seventeen elements has size six. -/

import D5.S3.Arith.FiniteFields.ProjectiveSidon
import Mathlib.Algebra.Field.ZMod

/-! # Projective 2-Sidon sets in the affine line over the field with seventeen elements

This is the affine case `q = 17`, `h = 2` of
[Nagy and Weiner, Problem 6.4](https://arxiv.org/html/2610.28541v1#S6.Thmtheorem4).
The lower bound checks the six-element set against all admissible normalized
coefficient triples. The upper bound finds three distinct solution pairs in
every seven-element set containing zero and one.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Arith.FiniteFields.ProjectiveSidon17

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

private abbrev F := ZMod 17

/-- The affine projective 2-Sidon property over the field with seventeen elements. -/
def IsProjectiveTwoSidon (s : Finset (ZMod 17)) : Prop :=
  ProjectiveSidon.IsProjectiveTwoSidon s

open ProjectiveSidon (rejects card_le_of_certificate checkGood checkGood_sound)

private def remaining : List F := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]

private theorem remaining_univ :
    (remaining : Multiset F) = (((Finset.univ : Finset F).erase 0).erase 1).val := by
  decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
private theorem certificate_valid :
    ((remaining.sublistsLen 5).all fun l => rejects (0 :: 1 :: l)) = true := by
  decide +kernel

private def witness : List F := [0, 1, 4, 8, 11, 16]

set_option maxHeartbeats 5000000 in
private theorem witness_valid : checkGood remaining witness = true := by
  decide +kernel

/-- The listed affine set attains the universal upper bound of six. -/
theorem result :
    ({0, 1, 4, 8, 11, 16} : Finset (ZMod 17)).card = 6 ∧
      IsProjectiveTwoSidon ({0, 1, 4, 8, 11, 16} : Finset (ZMod 17)) ∧
      ∀ s : Finset (ZMod 17), IsProjectiveTwoSidon s → s.card ≤ 6 := by
  exact ⟨by decide +kernel, checkGood_sound remaining remaining_univ witness witness_valid,
    card_le_of_certificate remaining 5 remaining_univ certificate_valid⟩

end D5.S3.Arith.FiniteFields.ProjectiveSidon17
