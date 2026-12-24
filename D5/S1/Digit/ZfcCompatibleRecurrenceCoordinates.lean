/- GID: D5/S1/Digit/ZfcCompatibleRecurrenceCoordinates
   generality: G
   mirror-B: D5/B/S1/Digit/ZfcCompatibleRecurrenceCoordinates
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every Fibonacci recurrence observation has two integer coordinates, with an explicit reconstruction formula. -/

import Mathlib.Tactic
import OmegaMath.Arithmetic.WDigits
import OmegaBuild.Commands

compile_only_with_mathlib

set_option autoImplicit false

namespace D5.S1.Digit.ZfcCompatibleRecurrenceCoordinates

variable {A : Type*} [AddCommGroup A]

noncomputable def goldenWeight (n : Nat) : Nat := Omega.Arithmetic.WDigits.wValue n

def companionWeight (n : Nat) : Nat := Omega.Nat.fib n.succ

/-- The two initial coordinates reconstruct every sequence obeying the Fibonacci rule. -/
theorem recurrence_two_coordinate_reconstruction
    (w : Nat → A)
    (hrec : ∀ n, w (n + 2) = w (n + 1) + w n) :
    ∀ n, w n =
      (goldenWeight n : Nat) • (w 1 - w 0) +
        (companionWeight n : Nat) • (2 • w 0 - w 1) := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero =>
      change w 0 = (1 : Nat) • (w 1 - w 0) + (1 : Nat) • (2 • w 0 - w 1)
      simp only [one_smul]
      abel
  | one =>
      change w 1 = (2 : Nat) • (w 1 - w 0) + (1 : Nat) • (2 • w 0 - w 1)
      simp only [one_smul]
      abel
  | more n ih0 ih1 =>
      have g : goldenWeight (n + 2) = goldenWeight n + goldenWeight (n + 1) :=
        Omega.Arithmetic.WDigits.wValue_add_two n
      have h : companionWeight (n + 2) = companionWeight n + companionWeight (n + 1) :=
        Omega.Nat.fib_add_two (n := n.succ)
      rw [hrec n, ih1, ih0, g, h, add_nsmul, add_nsmul]
      abel

end D5.S1.Digit.ZfcCompatibleRecurrenceCoordinates
