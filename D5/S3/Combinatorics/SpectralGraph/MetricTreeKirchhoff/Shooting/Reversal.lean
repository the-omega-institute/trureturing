/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Shooting/Reversal
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Metric-tree Kirchhoff proof of Question 9.2: Reversal. -/

import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Shooting.Kirchhoff
import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Shooting.Extrema

noncomputable section

open Set

namespace Pineda42339

private inductive Operation
  | rotation (angle : ℝ)
  | jump (coefficient : ℝ)

private def applyOperation (op : Operation) (z : State) : State :=
  match op with
  | .rotation angle => rotate angle z
  | .jump a => shear a z

private def operations (last k : ℝ) : List Attachment → List Operation
  | [] => [.rotation (k * last)]
  | (h, ls) :: rest => .rotation (k * h) :: .jump (coefficient ls k) :: operations last k rest

private def runOperations (ops : List Operation) (z : State) : State :=
  ops.foldl (fun z op => applyOperation op z) z

private lemma runOperations_eq_transfer (last k : ℝ) (xs : List Attachment) (z : State) :
    runOperations (operations last k xs) z = transfer last k xs z := by
  induction xs generalizing z with
  | nil => rfl
  | cons entry xs ih =>
      rcases entry with ⟨h, ls⟩
      exact ih (step (k * h) (coefficient ls k) z)

def reflectState (z : State) : State := (z.1, -z.2)

private lemma reflect_operation (op : Operation) (z : State) :
    applyOperation op (reflectState (applyOperation op z)) = reflectState z := by
  cases op with
  | rotation θ =>
      have heq : reflectState (rotate θ z) = rotate (-θ) (reflectState z) := by
        apply Prod.ext <;> simp only [reflectState, rotate, Real.cos_neg, Real.sin_neg] <;> ring
      change rotate θ (reflectState (rotate θ z)) = _
      rw [heq, rotate_rotate, neg_add_cancel]
      apply Prod.ext <;> simp [rotate]
  | jump a =>
      apply Prod.ext
      · rfl
      · simp only [applyOperation, reflectState, shear]
        ring

private lemma runOperations_reverse (ops : List Operation) (z : State) :
    runOperations ops.reverse (reflectState (runOperations ops z)) = reflectState z := by
  induction ops generalizing z with
  | nil => rfl
  | cons op ops ih =>
      simp only [List.reverse_cons, runOperations, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [show ops.reverse.foldl (fun z op => applyOperation op z)
        (reflectState (ops.foldl (fun z op => applyOperation op z) (applyOperation op z))) =
          reflectState (applyOperation op z) from ih _]
      exact reflect_operation op z

/-- Reverse the order and carry each gap across its adjacent attachment. -/
def reverseLayout (last : ℝ) : List Attachment → ℝ × List Attachment
  | [] => (last, [])
  | (h, ls) :: rest =>
      let rev := reverseLayout last rest
      (h, rev.2 ++ [(rev.1, ls)])

private lemma operations_append_single (last h k : ℝ) (xs : List Attachment) (ls : List ℝ) :
    operations last k (xs ++ [(h, ls)]) =
      operations h k xs ++ [.jump (coefficient ls k), .rotation (k * last)] := by
  induction xs with
  | nil => rfl
  | cons entry xs ih =>
      rcases entry with ⟨g, bs⟩
      simp [operations, ih]

private lemma operations_reverseLayout (last k : ℝ) (xs : List Attachment) :
    operations (reverseLayout last xs).1 k (reverseLayout last xs).2 =
      (operations last k xs).reverse := by
  induction xs with
  | nil => rfl
  | cons entry xs ih =>
      rcases entry with ⟨h, ls⟩
      simp only [reverseLayout, operations, operations_append_single, ih, List.reverse_cons,
        List.append_assoc, List.singleton_append]

theorem transfer_reverseLayout (last k : ℝ) (xs : List Attachment) (z : State) :
    transfer (reverseLayout last xs).1 k (reverseLayout last xs).2
      (reflectState (transfer last k xs z)) = reflectState z := by
  rw [← runOperations_eq_transfer, ← runOperations_eq_transfer, operations_reverseLayout]
  exact runOperations_reverse _ _

private lemma totalLength_append_single (last h : ℝ) (xs : List Attachment) (ls : List ℝ) :
    totalLength last (xs ++ [(h, ls)]) = totalLength h xs + last := by
  induction xs with
  | nil => rfl
  | cons entry xs ih =>
      rcases entry with ⟨g, bs⟩
      simp only [List.cons_append, totalLength, ih]
      ring

theorem totalLength_reverseLayout (last : ℝ) (xs : List Attachment) :
    totalLength (reverseLayout last xs).1 (reverseLayout last xs).2 = totalLength last xs := by
  induction xs with
  | nil => rfl
  | cons entry xs ih =>
      rcases entry with ⟨h, ls⟩
      simp only [reverseLayout, totalLength, totalLength_append_single, ih]
      ring

theorem reverseLayout_fits (D last : ℝ) (xs : List Attachment) (h : Fits D xs) :
    Fits D (reverseLayout last xs).2 := by
  induction xs with
  | nil => exact h
  | cons entry xs ih =>
      rcases entry with ⟨gap, ls⟩
      intro e he l hl
      change e ∈ (reverseLayout last xs).2 ++ [((reverseLayout last xs).1, ls)] at he
      rcases List.mem_append.mp he with he | he
      · exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) e he l hl
      · have heq := List.mem_singleton.mp he
        subst e
        exact h (gap, ls) (by simp) l hl

private lemma transfer_ne_zero (last k : ℝ) (xs : List Attachment) {z : State}
    (hz : z ≠ (0, 0)) : transfer last k xs z ≠ (0, 0) := by
  induction xs generalizing z with
  | nil => exact rotate_ne_zero _ hz
  | cons entry xs ih =>
      rcases entry with ⟨h, ls⟩
      exact ih (step_ne_zero _ _ hz)

theorem terminal_second_eq_zero_iff_reverseLayout (last k : ℝ) (xs : List Attachment) :
    (terminal last xs k).2 = 0 ↔
      (terminal (reverseLayout last xs).1 (reverseLayout last xs).2 k).2 = 0 := by
  let rev := reverseLayout last xs
  have hexchange := transfer_reverseLayout last k xs (1, 0)
  constructor
  · intro h
    have hnz := transfer_ne_zero last k xs (z := (1, 0)) (by simp)
    have ha : (terminal last xs k).1 ≠ 0 := fun ha => hnz (Prod.ext ha h)
    have hscaled := congrArg Prod.snd (transfer_scale rev.1 k rev.2 (1, 0) (terminal last xs k).1)
    have hinput : ((terminal last xs k).1 * 1, (terminal last xs k).1 * 0) =
        reflectState (transfer last k xs (1, 0)) := by
      apply Prod.ext
      · simp [terminal, reflectState]
      · change (terminal last xs k).1 * 0 = -(terminal last xs k).2
        rw [h, mul_zero, neg_zero]
    rw [hinput] at hscaled
    have ho := congrArg Prod.snd hexchange
    change (transfer rev.1 k rev.2 (reflectState (transfer last k xs (1, 0)))).2 = -(0 : ℝ) at ho
    rw [neg_zero] at ho
    rw [ho] at hscaled
    exact (mul_eq_zero.mp hscaled.symm).resolve_left ha
  · intro h
    -- Apply the inverse identity to a shot run from the other endpoint.
    let ops := operations last k xs
    have hback := runOperations_reverse ops.reverse (1, 0)
    simp only [List.reverse_reverse] at hback
    have hr : runOperations ops.reverse (1, 0) = terminal rev.1 rev.2 k := by
      rw [← operations_reverseLayout, runOperations_eq_transfer]
      rfl
    rw [hr, runOperations_eq_transfer] at hback
    have hnz := transfer_ne_zero rev.1 k rev.2 (z := (1, 0)) (by simp)
    have ha : (terminal rev.1 rev.2 k).1 ≠ 0 := fun ha => hnz (Prod.ext ha h)
    have hscaled := congrArg Prod.snd (transfer_scale last k xs (1, 0) (terminal rev.1 rev.2 k).1)
    have hinput : ((terminal rev.1 rev.2 k).1 * 1, (terminal rev.1 rev.2 k).1 * 0) =
        reflectState (terminal rev.1 rev.2 k) := by
      apply Prod.ext
      · simp [reflectState]
      · change (terminal rev.1 rev.2 k).1 * 0 = -(terminal rev.1 rev.2 k).2
        change (terminal rev.1 rev.2 k).2 = 0 at h
        rw [h, mul_zero, neg_zero]
    rw [hinput, hback] at hscaled
    have hz : (terminal rev.1 rev.2 k).1 * (terminal last xs k).2 = 0 := by
      simpa only [reflectState, neg_zero, terminal] using hscaled.symm
    exact (mul_eq_zero.mp hz).resolve_left ha

theorem neumannRoots_reverseLayout (last : ℝ) (xs : List Attachment) :
    neumannRoots (reverseLayout last xs).1 (reverseLayout last xs).2 = neumannRoots last xs := by
  ext k
  simp only [neumannRoots, mem_ofPred_eq, totalLength_reverseLayout,
    terminal_second_eq_zero_iff_reverseLayout last k xs]

end Pineda42339
