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
import OmegaMath.Combinatorics.ListSlots

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace GilLopezWeiner.Decoration

variable {α : Type*}

/-- A Boolean characteristic list, in tuple order, for the marked slots. -/
def Slots (k j : Nat) :=
  {mask : List Bool // mask.length = k ∧ mask.countP id = j}

export Omega.ListSlots (fillSlots fillSlots_partition partition_fillSlots partition_length
  partition_weight marked_slot_count)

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
           change k = j + _ at hl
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
