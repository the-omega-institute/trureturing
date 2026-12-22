/- GID: D5/S3/Combinatorics/Graph/EdgeColouring/ColumnPermutation
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/EdgeColouring/ColumnPermutation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Reusable unit-displacement specification for residual column permutations.
-/

import Mathlib.Tactic.Ring
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Basic

namespace ColumnPermutation

abbrev Offset (n : ℕ) := {d : ZMod n // d ≠ 0 ∧ d ≠ 1}

/-- A column permutation carrying the exact unit-displacement obligation used by
residual factors. -/
structure Witness (n : ℕ) where
  perm : Offset n ≃ Offset n
  unit_displacement : ∀ d, IsUnit ((perm d).1 - d.1)

private def swap5 : Equiv.Perm (Offset 5) :=
  Equiv.swap ⟨2, by decide⟩ ⟨3, by decide⟩ |>.trans
    (Equiv.swap ⟨4, by decide⟩ ⟨3, by decide⟩)

/-- The preregistered modulus-five cycle on the residual offsets. -/
def witness5 : Witness 5 where
  perm := swap5
  unit_displacement := by
    intro d
    fin_cases d
    all_goals decide

private def swap7 : Equiv.Perm (Offset 7) :=
  (Equiv.swap ⟨4, by decide⟩ ⟨6, by decide⟩).trans
    ((Equiv.swap ⟨2, by decide⟩ ⟨3, by decide⟩).trans
      (Equiv.swap ⟨2, by decide⟩ ⟨5, by decide⟩))

/-- The preregistered modulus-seven exceptional permutation. -/
def witness7 : Witness 7 where
  perm := swap7
  unit_displacement := by
    intro d
    fin_cases d
    all_goals decide

/-- The step after multiplying the residual offsets by four. -/
def scaledStep (n x : ℕ) : ℕ :=
  if x = 1 then n - 1
  else if x = n - 1 then 1
  else if x = 2 then 3
  else if x = 3 then 2
  else if x = 5 then 6
  else if x = 6 then 7
  else if x = 7 then 5
  else if x % 2 = 0 then x + 1 else x - 1

/-- After scaling the residual offsets by four, the step stays in the allowed set
and has unit displacement for every odd modulus of size at least nine. -/
theorem scaledStep_spec {n x : ℕ} (hn : 9 ≤ n) (ho : Odd n)
    (hx : x < n) (h0 : x ≠ 0) (h4 : x ≠ 4) :
    scaledStep n x < n ∧ scaledStep n x ≠ 0 ∧ scaledStep n x ≠ 4 ∧
      IsUnit ((scaledStep n x : ZMod n) - (x : ZMod n)) := by
  have hp := Nat.odd_iff.mp ho
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals try (unfold scaledStep; split_ifs <;> omega)
  have htwo : IsUnit (2 : ZMod n) := ZMod.isUnit_iff_coprime 2 n |>.mpr ho.coprime_two_left
  have hlast : ((n - 1 : ℕ) : ZMod n) = -1 := by
    rw [Nat.cast_sub (show 1 ≤ n by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
  unfold scaledStep
  split_ifs with h1 hlast' h2 h3 h5 h6 h7 hpar
  · subst x
    simpa [hlast, show (-1 : ZMod n) - 1 = -2 by ring] using htwo.neg
  · subst x
    rw [hlast]
    simpa [show (1 : ZMod n) - -1 = 2 by ring] using htwo
  · subst x
    simp [show (3 : ZMod n) - 2 = 1 by ring]
  · subst x
    simp [show (2 : ZMod n) - 3 = -1 by ring]
  · subst x
    simp [show (6 : ZMod n) - 5 = 1 by ring]
  · subst x
    simp [show (7 : ZMod n) - 6 = 1 by ring]
  · subst x
    simpa [show (5 : ZMod n) - 7 = -2 by ring] using htwo.neg
  · simp [Nat.cast_add]
  · rw [Nat.cast_sub (show 1 ≤ x by omega), Nat.cast_one,
      show (x : ZMod n) - 1 - x = -1 by ring]
    exact isUnit_neg_one



/-- At modulus five, the distinguished transition is from 3 to 2. -/
theorem witness5_half :
    (witness5.perm ⟨3, by decide⟩).1 = (2 : ZMod 5) := by decide

/-- At modulus seven, the distinguished transition is from 4 to 6. -/
theorem witness7_half :
    (witness7.perm ⟨4, by decide⟩).1 = (6 : ZMod 7) := by decide

end ColumnPermutation
