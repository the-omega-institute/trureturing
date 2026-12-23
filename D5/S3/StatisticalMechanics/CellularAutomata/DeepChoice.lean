/- GID: D5/S3/StatisticalMechanics/CellularAutomata/DeepChoice
   generality: I
   mirror-B: D5/B/S3/StatisticalMechanics/CellularAutomata/DeepChoice
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The bit-parity choice rule depends on each internal bit in its balanced branch and ignores the internal states in its unbalanced branch. -/

import Mathlib.Data.List.Basic

namespace D5.S3.StatisticalMechanics.CellularAutomata.DeepChoice

private def parity {n : Nat} (w : BitVec n) : Bool :=
  decide (w.cpopNatRec n 0 % 2 = 1)

private def aggregate (xs : List (BitVec 9)) : BitVec 9 :=
  xs.foldl (· ^^^ ·) 42

def choose (shell environment : BitVec 3) (xs : List (BitVec 9)) : Bool :=
  if parity shell != parity environment then parity shell
  else parity (aggregate xs)

example :
    choose 5 1 [42, 0] = false ∧ choose 5 1 [43, 0] = false ∧
    choose 5 1 [42, 1] = false ∧ choose 5 5 [42, 0] = false ∧
    choose 5 5 [43, 0] = true ∧ choose 5 5 [42, 1] = true := by
  decide +kernel

private theorem fold_xor_seed (xs : List (BitVec 9)) (a m : BitVec 9) :
    xs.foldl (· ^^^ ·) (a ^^^ m) = (xs.foldl (· ^^^ ·) a) ^^^ m := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [show ((a ^^^ m) ^^^ x) = ((a ^^^ x) ^^^ m) by ac_rfl]
    exact ih _

private theorem aggregate_flip (before after : List (BitVec 9)) (u m : BitVec 9) :
    aggregate (before ++ (u ^^^ m) :: after) =
      aggregate (before ++ u :: after) ^^^ m := by
  simp only [aggregate, List.foldl_append, List.foldl_cons, ← BitVec.xor_assoc]
  rw [fold_xor_seed]

private theorem mask_flip : ∀ (u : BitVec 9) (i : Fin 9),
    parity (u ^^^ ((1 : BitVec 9) <<< i.val)) ≠ parity u := by
  decide +kernel

theorem balanced_bit_flip (shell environment : BitVec 3)
    (balanced : parity shell = parity environment) (before after : List (BitVec 9))
    (u : BitVec 9) (i : Fin 9) :
    choose shell environment (before ++ (u ^^^ ((1 : BitVec 9) <<< i.val)) :: after) ≠
      choose shell environment (before ++ u :: after) := by
  simp only [choose, balanced, bne_self_eq_false, Bool.false_eq_true, ite_false]
  rw [aggregate_flip]
  exact mask_flip _ _

theorem unbalanced_independence (shell environment : BitVec 3)
    (unbalanced : parity shell ≠ parity environment) (xs ys : List (BitVec 9)) :
    choose shell environment xs = choose shell environment ys := by
  have h : (parity shell != parity environment) = true := by simpa using unbalanced
  simp [choose, h]

private theorem shell_environment_sensitivity :
    (∀ i : Fin 3, choose (5 ^^^ ((1 : BitVec 3) <<< i.val)) 5 [42, 0] ≠
        choose 5 5 [42, 0]) ∧
    (∀ i : Fin 3, choose 5 (5 ^^^ ((1 : BitVec 3) <<< i.val)) [43, 0] ≠
        choose 5 5 [43, 0]) := by
  decide +kernel



private theorem fold_zeros (n : Nat) (a : BitVec 9) :
    (List.replicate n 0).foldl (· ^^^ ·) a = a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.foldl_cons]
    change (List.replicate n 0).foldl (· ^^^ ·) (a ^^^ 0#9) = a
    rw [BitVec.xor_zero, ih]

private theorem zero_padding (shell environment : BitVec 3) (u : BitVec 9) (n : Nat) :
    choose shell environment (u :: List.replicate n 0) =
      choose shell environment [u, 0] := by
  unfold choose aggregate
  simp only [List.foldl_cons, List.foldl_nil]
  rw [fold_zeros]
  have hz : ((42 : BitVec 9) ^^^ u) ^^^ (0 : BitVec 9) = 42 ^^^ u :=
    BitVec.xor_zero
  rw [hz]

-- At any positive depth K = n+1, each shell bit and each environment bit
-- has its own sensitivity witness with the remaining layer words zero.
theorem every_positive_depth_boundary_sensitivity (n : Nat) :
    (∀ i : Fin 3,
      choose (5 ^^^ ((1 : BitVec 3) <<< i.val)) 5 (42 :: List.replicate n 0) ≠
        choose 5 5 (42 :: List.replicate n 0)) ∧
    (∀ i : Fin 3,
      choose 5 (5 ^^^ ((1 : BitVec 3) <<< i.val)) (43 :: List.replicate n 0) ≠
        choose 5 5 (43 :: List.replicate n 0)) := by
  simpa only [zero_padding] using shell_environment_sensitivity


end D5.S3.StatisticalMechanics.CellularAutomata.DeepChoice
