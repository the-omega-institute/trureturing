/- GID: D5/S3/Topology/CyclicSeamGrid/Monodromy
   generality: G
   mirror-B: D5/B/S3/Topology/CyclicSeamGrid/Monodromy
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Logic.Function.Iterate]
   utility: none
   digest: Iterating a vertical step through one full cyclic height applies the seam map exactly once. -/

import Mathlib.Logic.Function.Iterate
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Prod

namespace D5.S3.Topology.CyclicSeamGrid

open Function

set_option autoImplicit false


/-- Advance one row, applying the seam map only from the last row to row zero. -/
def step {X : Type*} {n : ℕ} (seam : X → X) (p : X × Fin (n + 1)) :
    X × Fin (n + 1) :=
  if h : p.2.val < n then (p.1, ⟨p.2.val + 1, by omega⟩)
  else (seam p.1, 0)

private theorem iterate_from_zero {X : Type*} {n : ℕ} (seam : X → X) (x : X)
    (k : ℕ) (hk : k < n + 1) :
    (step seam)^[k] (x, (0 : Fin (n + 1))) = (x, ⟨k, hk⟩) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [iterate_succ_apply', ih (by omega)]
      simp [step, show k < n by omega]

/-- A full vertical traversal acts by the seam map on the horizontal coordinate,
independently of the starting row. Even at height one, the seam is crossed exactly once. -/
theorem iterate_height {X : Type*} {n : ℕ} (seam : X → X)
    (p : X × Fin (n + 1)) :
    (step seam)^[n + 1] p = (seam p.1, p.2) := by
  have hzero (x : X) :
      (step seam)^[n + 1] (x, (0 : Fin (n + 1))) = (seam x, 0) := by
    rw [iterate_succ_apply', iterate_from_zero seam x n (by omega)]
    simp [step]
  obtain ⟨x, ⟨k, hk⟩⟩ := p
  rw [← iterate_from_zero seam x k hk, ← iterate_add_apply, Nat.add_comm (n + 1) k,
    iterate_add_apply, hzero, iterate_from_zero seam (seam x) k hk,
    iterate_from_zero seam x k hk]

/-- A nontrivial monodromy reversing a cyclic coordinate distinguishes the two
orders of a unit horizontal displacement and one full vertical traversal. -/
theorem reflection_order {n m : ℕ} (hm : 2 < m)
    (p : ZMod m × Fin (n + 1)) :
    let H := fun q : ZMod m × Fin (n + 1) => (q.1 + 1, q.2)
    let R := (step (fun u : ZMod m => -u))^[n + 1]
    R (H (R p)) = (p.1 - 1, p.2) ∧ R (H p) ≠ H (R p) := by
  dsimp only
  simp only [iterate_height]
  constructor
  · simp [sub_eq_add_neg, add_comm]
  · intro heq
    have h := congrArg Prod.fst heq
    change -(p.1 + 1) = -p.1 + 1 at h
    have hneg : -(1 : ZMod m) = 1 := by
      apply add_left_cancel (a := -p.1)
      simpa only [neg_add, add_comm] using h
    have htwo : (2 : ZMod m) = 0 := calc
      2 = 1 + 1 := (one_add_one_eq_two).symm
      _ = -1 + 1 := congrArg (fun a : ZMod m => a + (1 : ZMod m)) hneg.symm
      _ = 0 := neg_add_cancel (1 : ZMod m)
    have hh := congrArg ZMod.val htwo
    change ((2 : ℕ) : ZMod m).val = (0 : ZMod m).val at hh
    rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt hm] at hh
    omega

/-- Returning through a cyclic seam multiplies both fixed-point and exact
period-two counts of the seam by the number of rows. -/
theorem return_period_counts {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
    (seam : X → X) :
    let R := (step (n := n) seam)^[n + 1]
    (Finset.univ.filter (fun p : X × Fin (n + 1) => R p = p)).card =
      (Finset.univ.filter (fun x : X => seam x = x)).card * (n + 1) ∧
    (Finset.univ.filter (fun p : X × Fin (n + 1) => R p ≠ p ∧ R (R p) = p)).card =
      (Finset.univ.filter (fun x : X => seam x ≠ x ∧ seam (seam x) = x)).card * (n + 1) := by
  dsimp only
  have hfixed :
      (Finset.univ.filter (fun p : X × Fin (n + 1) => (step seam)^[n + 1] p = p)) =
        (Finset.univ.filter (fun x : X => seam x = x)).product Finset.univ := by
    ext p
    rcases p with ⟨x,k⟩
    simp [iterate_height]
  have hperiod :
      (Finset.univ.filter (fun p : X × Fin (n + 1) =>
        (step seam)^[n + 1] p ≠ p ∧
          (step seam)^[n + 1] ((step seam)^[n + 1] p) = p)) =
        (Finset.univ.filter (fun x : X => seam x ≠ x ∧ seam (seam x) = x)).product
          Finset.univ := by
    ext p
    rcases p with ⟨x,k⟩
    simp [iterate_height]
  rw [hfixed, hperiod]
  simp [Finset.card_product]

end D5.S3.Topology.CyclicSeamGrid
