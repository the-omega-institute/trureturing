/- GID: D5/S3/Combinatorics/Graph/TreeRecords/AttachmentRotation
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/TreeRecords/AttachmentRotation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Acyclic]
   utility: none
   digest: Left and right attachment rotations are inverse on the two record classes. -/

import D5.S3.Combinatorics.Graph.TreeRecords.RecordBlocks
import Mathlib.Data.Finset.Max
import Mathlib.Logic.Equiv.Basic

set_option autoImplicit false

namespace DuchiLillo

open Function Finset

namespace Tree

variable {n : ℕ} (T : Tree n)

/-- Successor among block heads, cycling through the boundary head 0.
Internal vertices are fixed. -/
private def nextHead (block : Label n → Label n) (x : Label n) : Label n :=
  if block x = x then
    let later := univ.filter fun y => block y = y ∧ x < y
    if h : later.Nonempty then later.min' h else 0
  else x

/-- Predecessor among block heads, cycling through the largest label.
Internal vertices are fixed. -/
private def prevHead (block : Label n → Label n) (x : Label n) : Label n :=
  if block x = x then
    let earlier := univ.filter fun y => block y = y ∧ y < x
    if h : earlier.Nonempty then earlier.max' h else Fin.last n
  else x

@[local simp] private theorem nextHead_last : nextHead T.block (Fin.last n) = 0 := by
  have h : ¬ (univ.filter fun y => T.block y = y ∧ Fin.last n < y).Nonempty := by
    rintro ⟨y, hy⟩
    exact (not_lt_of_ge (Fin.le_last y)) (mem_filter.mp hy).2.2
  simp [nextHead, T.block_top, h]

@[local simp] private theorem prevHead_zero : prevHead T.block 0 = Fin.last n := by
  simp [prevHead]

private theorem nextHead_of_internal {x : Label n} (hx : T.block x ≠ x) : nextHead T.block x = x := by
  simp [nextHead, hx]

private theorem prevHead_of_internal {x : Label n} (hx : T.block x ≠ x) : prevHead T.block x = x := by
  simp [prevHead, hx]

private theorem consecutive_nextHead {x : Label n} (hx : T.block x = x) (ht : x ≠ Fin.last n) :
    T.Consecutive x (nextHead T.block x) := by
  let later := univ.filter fun y => T.block y = y ∧ x < y
  have h : later.Nonempty :=
    ⟨Fin.last n, mem_filter.mpr ⟨mem_univ _, T.block_top, lt_of_le_of_ne (Fin.le_last x) ht⟩⟩
  have hmin := (mem_filter.mp (later.min'_mem h)).2
  have hv : nextHead T.block x = later.min' h := by
    simp only [nextHead, ite_eq_left hx]
    exact dite_eq_left h
  rw [hv]
  exact ⟨hx, hmin.1, hmin.2, fun y hy hxy => later.min'_le y (mem_filter.mpr ⟨mem_univ _, hy, hxy⟩)⟩

private theorem consecutive_prevHead {x : Label n} (hx : T.block x = x) (hz : x ≠ 0) :
    T.Consecutive (prevHead T.block x) x := by
  let earlier := univ.filter fun y => T.block y = y ∧ y < x
  have h : earlier.Nonempty :=
    ⟨0, mem_filter.mpr ⟨mem_univ _, T.block_zero, lt_of_le_of_ne (Fin.zero_le x) (Ne.symm hz)⟩⟩
  have hmax := (mem_filter.mp (earlier.max'_mem h)).2
  have hv : prevHead T.block x = earlier.max' h := by
    simp only [prevHead, ite_eq_left hx]
    exact dite_eq_left h
  rw [hv]
  exact T.consecutive_of_next_le hmax.1 hx hmax.2
    (fun y hy hyx => earlier.le_max' y (mem_filter.mpr ⟨mem_univ _, hy, hyx⟩))

private theorem Consecutive.nextHead_eq {T : Tree n} {a b : Label n} (h : T.Consecutive a b) :
    nextHead T.block a = b := by
  have hat : a ≠ Fin.last n := fun he => (not_lt_of_ge (he ▸ Fin.le_last b)) h.2.2.1
  have other := T.consecutive_nextHead h.1 hat
  exact le_antisymm (other.2.2.2 _ h.2.1 h.2.2.1) (h.2.2.2 _ other.2.1 other.2.2.1)

private theorem Consecutive.prevHead_eq {T : Tree n} {a b : Label n} (h : T.Consecutive a b) :
    prevHead T.block b = a := by
  have hb := ne_of_gt ((Fin.zero_le a).trans_lt h.2.2.1)
  have other := T.consecutive_prevHead h.2.1 hb
  exact le_antisymm (h.prev_le other.1 other.2.2.1) (other.prev_le h.1 h.2.2.1)

private theorem prevHead_nextHead (x : Label n) : prevHead T.block (nextHead T.block x) = x := by
  by_cases h : T.block x = x
  · by_cases hx : x = Fin.last n
    · simp [hx]
    · exact (T.consecutive_nextHead h hx).prevHead_eq
  · rw [T.nextHead_of_internal h, T.prevHead_of_internal h]

private theorem nextHead_prevHead (x : Label n) : nextHead T.block (prevHead T.block x) = x := by
  by_cases h : T.block x = x
  · by_cases hx : x = 0
    · simp [hx]
    · exact (T.consecutive_prevHead h hx).nextHead_eq
  · rw [T.prevHead_of_internal h, T.nextHead_of_internal h]

/-- Only the heads are permuted. The extra head 0 exchanges a root attachment
of value 0 with the first (respectively last) positive head. -/
private def headCycle : Label n ≃ Label n where
  toFun := nextHead T.block
  invFun := prevHead T.block
  left_inv := T.prevHead_nextHead
  right_inv := T.nextHead_prevHead

private theorem first_attachment_zero : T.parent (nextHead T.block 0) = 0 := by
  by_cases hx : (0 : Label n) = Fin.last n
  · rw [show nextHead T.block 0 = 0 from hx ▸ T.nextHead_last, T.parent_zero]
  · have h := T.consecutive_nextHead T.block_zero hx
    exact le_antisymm ((T.le_block_self _).trans (T.attachment_le_of_consecutive h))
      (Fin.zero_le _)

private def rotateParent (x : Label n) : Label n := T.parent (nextHead T.block x)

private def unrotateParent (x : Label n) : Label n := T.parent (prevHead T.block x)

private theorem rotate_legal (h : T.NoPair) : T.LegalReattachment T.rotateParent where
  root := T.first_attachment_zero
  internal x hx := congrArg T.parent (T.nextHead_of_internal hx)
  earlier x hx := by
    by_cases ht : x = Fin.last n
    · simpa [rotateParent, ht, T.parent_zero] using lt_of_le_of_ne (Fin.zero_le x) (Ne.symm hx.1)
    · have hnext := T.consecutive_nextHead ((T.block_eq_iff x).mpr (Or.inr hx)) ht
      exact (T.noPair_iff_earlier.mp h) _ _ hx.1 hnext

private theorem unrotate_legal (ht : T.parent (Fin.last n) = 0) : T.LegalReattachment T.unrotateParent where
  root := by simpa [unrotateParent] using ht
  internal x hx := congrArg T.parent (T.prevHead_of_internal hx)
  earlier x hx := by
    have hprev := T.consecutive_prevHead ((T.block_eq_iff x).mpr (Or.inr hx)) hx.1
    calc
      T.block (T.unrotateParent x) ≤ prevHead T.block x := by
        have h := T.le_block (CayleyParent.hits_trans (CayleyParent.hits_step T.parent (prevHead T.block x)) (T.block_reached _))
        simpa only [unrotateParent, hprev.1] using h
      _ < x := hprev.2.2.1

def rotate (h : T.NoPair) : Tree n := T.reattach T.rotateParent (T.rotate_legal h)

def unrotate (h : T.parent (Fin.last n) = 0) : Tree n :=
  T.reattach T.unrotateParent (T.unrotate_legal h)

@[simp] theorem rotate_last_parent (h : T.NoPair) : (T.rotate h).parent (Fin.last n) = 0 := by
  simp [rotate, rotateParent, T.parent_zero]

@[simp] theorem unrotate_noPair (h : T.parent (Fin.last n) = 0) : (T.unrotate h).NoPair := by
  apply (Tree.noPair_iff_earlier _).mpr
  intro a b ha hab
  simp only [unrotate, reattach_block, Consecutive] at hab
  simp only [unrotate, reattach_parent, reattach_block, unrotateParent]
  rw [Consecutive.prevHead_eq (show T.Consecutive a b from hab)]
  exact (T.record_iff a).mp (T.record_of_block_eq ha hab.1)

theorem unrotate_rotate (h : T.NoPair) :
    (T.rotate h).unrotate (T.rotate_last_parent h) = T := by
  apply Tree.ext
  funext x
  change T.parent (nextHead T.block (prevHead (T.rotate h).block x)) = T.parent x
  rw [show (T.rotate h).block = T.block from funext (T.reattach_block _ _), T.nextHead_prevHead]

theorem rotate_unrotate (h : T.parent (Fin.last n) = 0) :
    (T.unrotate h).rotate (T.unrotate_noPair h) = T := by
  apply Tree.ext
  funext x
  change T.parent (prevHead T.block (nextHead (T.unrotate h).block x)) = T.parent x
  rw [show (T.unrotate h).block = T.block from funext (T.reattach_block _ _), T.prevHead_nextHead]

/-- Corollary 3.7 as an explicit equivalence for every positive order.
Writing the order as `m + 1` makes the largest label nonzero. -/
def directBijection (m : ℕ) :
    {T : Tree (m + 1) // T.NoPair} ≃
      {T : Tree (m + 1) // T.parent (Fin.last (m + 1)) = 0} where
  toFun T := ⟨T.val.rotate T.property, T.val.rotate_last_parent T.property⟩
  invFun T := ⟨T.val.unrotate T.property, T.val.unrotate_noPair T.property⟩
  left_inv T := Subtype.ext (T.val.unrotate_rotate T.property)
  right_inv T := Subtype.ext (T.val.rotate_unrotate T.property)

/-- Cut the attachment edges, represented by a self-parent at each block head. -/
def cutParent (x : Label n) : Label n :=
  if T.block x = x then x else T.parent x

theorem cut_reaches_iff {x y : Label n} (hy : T.block y = y) :
    Reaches T.cutParent x y ↔ T.block x = y := by
  constructor
  · rintro ⟨k, hk⟩
    have same_block (z : Label n) : T.block (T.cutParent z) = T.block z := by
      by_cases hz : T.block z = z
      · rw [cutParent, ite_eq_left hz]
      · rw [cutParent, ite_eq_right hz, T.block_parent_eq_of_internal hz]
    have same_along (j : ℕ) : T.block (T.cutParent^[j] x) = T.block x := by
      induction j with
      | zero => rfl
      | succ j ih => rw [iterate_succ_apply', same_block, ih]
    simpa only [hk, hy] using (same_along k).symm
  · intro hb
    rw [← hb]
    apply reaches_block_of_internal
    intro z hz
    rw [cutParent, ite_eq_right hz]

private theorem reattach_cutParent (q : Label n → Label n) (h : T.LegalReattachment q) :
    (T.reattach q h).cutParent = T.cutParent := by
  funext x
  simp only [cutParent, reattach_block, reattach_parent]
  split
  · rfl
  · rename_i hx
    exact h.internal x hx

theorem rotate_cutParent (h : T.NoPair) : (T.rotate h).cutParent = T.cutParent :=
  T.reattach_cutParent _ _

theorem unrotate_cutParent (h : T.parent (Fin.last n) = 0) :
    (T.unrotate h).cutParent = T.cutParent :=
  T.reattach_cutParent _ _

/-- The paper's record code has one entry for each label strictly between 0 and n. -/
def recordCode (x : {x : Label n // x ≠ 0 ∧ x ≠ Fin.last n}) : Label n :=
  if T.Record x.val then T.parent (nextHead T.block x.val) else T.parent x.val

theorem rotate_parent_eq_recordCode (h : T.NoPair)
    (x : {x : Label n // x ≠ 0 ∧ x ≠ Fin.last n}) :
    (T.rotate h).parent x.val = T.recordCode x := by
  change T.parent (nextHead T.block x.val) = T.recordCode x
  by_cases hr : T.Record x.val
  · simp [recordCode, hr]
  · have hi : T.block x.val ≠ x.val := fun he => hr (T.record_of_block_eq x.property.1 he)
    simp [recordCode, hr, T.nextHead_of_internal hi]

/-- Parent fiber sizes are child counts after discarding the root self-parent. -/
def childCount (v : Label n) : ℕ :=
  (univ.filter fun x => x ≠ 0 ∧ T.parent x = v).card

private theorem card_parent_fiber (v : Label n) :
    Fintype.card {x : Label n // T.parent x = v} =
      T.childCount v + (if v = 0 then 1 else 0) := by
  classical
  let fiber := univ.filter fun x => T.parent x = v
  have hc : Fintype.card {x : Label n // T.parent x = v} = fiber.card := by
    rw [Fintype.card_of_subtype fiber (by simp [fiber])]
  have herase : fiber.erase 0 = univ.filter fun x => x ≠ 0 ∧ T.parent x = v := by
    ext x
    simp [fiber]
  rw [hc, childCount, ← herase]
  by_cases hv : v = 0
  · have hz : 0 ∈ fiber := by simp [fiber, T.parent_zero, hv]
    simpa only [hv, ite_true] using (Finset.card_erase_add_one hz).symm
  · have hz : 0 ∉ fiber := by simpa [fiber, T.parent_zero] using Ne.symm hv
    simp [Finset.erase_eq_of_notMem hz, hv]

theorem rotate_childCount (h : T.NoPair) (v : Label n) :
    (T.rotate h).childCount v = T.childCount v := by
  have e : {x : Label n // (T.rotate h).parent x = v} ≃ {x : Label n // T.parent x = v} :=
    T.headCycle.subtypeEquiv fun _ => Iff.rfl
  have hc := Fintype.card_congr e
  rw [(T.rotate h).card_parent_fiber, T.card_parent_fiber] at hc
  exact Nat.add_right_cancel hc

theorem unrotate_childCount (h : T.parent (Fin.last n) = 0) (v : Label n) :
    (T.unrotate h).childCount v = T.childCount v := by
  have hc := (T.unrotate h).rotate_childCount (T.unrotate_noPair h) v
  rw [T.rotate_unrotate h] at hc
  exact hc.symm

end Tree

end DuchiLillo
