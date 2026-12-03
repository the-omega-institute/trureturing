/- GID: D5/S3/Combinatorics/GilLopezWeiner/DecorationSlots
   generality: G
   mirror-B: none(waiver:covered-by-gil-lopez-weiner-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Boolean masks for ordered marked and unmarked slots. -/

import Mathlib.Data.List.Basic
import Mathlib.Logic.Equiv.Defs
import Lean.Elab.Tactic.Omega

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace GilLopezWeiner.Decoration

variable {α : Type*}

/-- A Boolean characteristic list, in tuple order, for the marked slots. -/
def Slots (k j : Nat) :=
  {mask : List Bool // mask.length = k ∧ mask.countP id = j}

/-- Consume one entry from the indicated ordered list at each slot. -/
def fillSlots : List Bool → List α → List α → List α
  | true :: mask, x :: core, free => x :: fillSlots mask core free
  | false :: mask, core, x :: free => x :: fillSlots mask core free
  | _, _, _ => []

theorem fillSlots_partition (marked : α → Bool) (xs : List α) :
    fillSlots (xs.map marked) (xs.filter marked) (xs.filter (!marked ·)) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : marked x <;> simp [h, fillSlots, ih]

theorem partition_fillSlots (marked : α → Bool) (mask : List Bool)
    (core free : List α)
    (hc : core.length = mask.countP id)
    (hf : free.length = mask.countP (! ·))
    (hcore : ∀ x ∈ core, marked x = true)
    (hfree : ∀ x ∈ free, marked x = false) :
    let xs := fillSlots mask core free
    xs.map marked = mask ∧ xs.filter marked = core ∧ xs.filter (!marked ·) = free := by
  induction mask generalizing core free with
  | nil =>
    simp at hc hf
    subst core
    subst free
    exact ⟨rfl, rfl, rfl⟩
  | cons bit mask ih =>
    cases bit with
    | false =>
      cases free with
      | nil => simp at hf
      | cons x free =>
        have hx := hfree x (by simp)
        have hr := ih core free (by simpa using hc) (by simpa using hf) hcore
          (fun y hy => hfree y (List.mem_cons_of_mem _ hy))
        simp [fillSlots, hx, hr.1, hr.2.1, hr.2.2]
    | true =>
      cases core with
      | nil => simp at hc
      | cons x core =>
        have hx := hcore x (by simp)
        have hr := ih core free (by simpa using hc) (by simpa using hf)
          (fun y hy => hcore y (List.mem_cons_of_mem _ hy)) hfree
        simp [fillSlots, hx, hr.1, hr.2.1, hr.2.2]

theorem partition_length (marked : α → Bool) (xs : List α) :
    xs.length = (xs.filter marked).length + (xs.filter (!marked ·)).length := by
  have h := xs.length_eq_countP_add_countP marked
  change xs.length = xs.countP marked + xs.countP (!marked ·) at h
  simpa only [List.countP_eq_length_filter] using h

theorem partition_weight (marked : α → Bool) (weight : α → Nat) (xs : List α) :
    (xs.map weight).sum =
      ((xs.filter marked).map weight).sum + ((xs.filter (!marked ·)).map weight).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : marked x <;> simp [h, ih, Nat.add_assoc, Nat.add_left_comm]

theorem marked_slot_count (marked : α → Bool) (xs : List α) :
    (xs.map marked).countP id = (xs.filter marked).length := by
  rw [List.countP_map, List.countP_eq_length_filter]
  rfl

/-- The occupied slots, marked core, and unmarked list with their exact lengths. -/
abbrev SlotData (marked : α → Bool) (k j : Nat) :=
  Slots k j ×
    {core : List α // core.length = j ∧ ∀ x ∈ core, marked x = true} ×
    {free : List α // free.length = k - j ∧ ∀ x ∈ free, marked x = false}

def slotEquiv (marked : α → Bool) (k j : Nat) :
    {xs : List α // xs.length = k ∧ (xs.filter marked).length = j} ≃
      SlotData marked k j where
  toFun xs :=
    (⟨xs.val.map marked, by simp [xs.property.1], (marked_slot_count _ _).trans xs.property.2⟩,
      ⟨xs.val.filter marked, xs.property.2, fun x hx => (List.mem_filter.mp hx).2⟩,
      ⟨xs.val.filter (!marked ·),
        by have hl := partition_length marked xs.val
           rw [xs.property.1, xs.property.2] at hl
           omega,
        fun x hx => by simpa using (List.mem_filter.mp hx).2⟩)
  invFun data := by
    obtain ⟨⟨mask, hlen, hcount⟩, ⟨core, hc, hm⟩, ⟨free, hf, hu⟩⟩ := data
    have hcounts := mask.length_eq_countP_add_countP id
    have hfree : free.length = mask.countP (! ·) := by
      change mask.length = mask.countP id + mask.countP (! ·) at hcounts
      omega
    obtain ⟨hmask, hcore, _⟩ :=
      partition_fillSlots marked mask core free (hc.trans hcount.symm) hfree hm hu
    refine ⟨fillSlots mask core free, ?_, (congrArg List.length hcore).trans hc⟩
    simpa using (congrArg List.length hmask).trans hlen
  left_inv xs := Subtype.ext (fillSlots_partition marked xs.val)
  right_inv data := by
    obtain ⟨⟨mask, hlen, hcount⟩, ⟨core, hc, hm⟩, ⟨free, hf, hu⟩⟩ := data
    have hcounts := mask.length_eq_countP_add_countP id
    change mask.length = mask.countP id + mask.countP (! ·) at hcounts
    have hfree : free.length = mask.countP (! ·) := by omega
    obtain ⟨hmask, hcore, hrest⟩ :=
      partition_fillSlots marked mask core free (hc.trans hcount.symm) hfree hm hu
    exact Prod.ext (Subtype.ext hmask) (Prod.ext (Subtype.ext hcore) (Subtype.ext hrest))


end GilLopezWeiner.Decoration
