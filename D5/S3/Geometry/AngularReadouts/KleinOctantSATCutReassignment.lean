/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATCutReassignment
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATCutReassignment
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Moving a binary input partition to a reference cut expands each separated product or existential certificate by a factor of two per changed coordinate. Each side independently verifies its half of the guessed bits. -/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATCutReassignment
set_option autoImplicit false

open Finset
variable {α : Type*} [DecidableEq α]
abbrev View (C : Finset α) := ↥C → Bool
abbrev Outside (C : Finset α) := {p : α // p∉C} → Bool
abbrev Guess (D Q : Finset α) := View (Q \ D) × View (D \ Q)
def distance (D Q : Finset α) := (Q \ D).card+(D \ Q).card

theorem guesses (D Q : Finset α) : Fintype.card (Guess D Q)=2^(distance D Q) := by
  simp [Guess,View,distance,pow_add]

def mergeBits (D : Finset α) (a b : α → Bool) (p : α) := if p∈D then a p else b p

def readLeft (Q : Finset α) (x : α → Bool) : View Q := fun p => x p
def readRight (Q : Finset α) (x : α → Bool) : Outside Q := fun p => x p

private def actual (D Q : Finset α) (a b : α → Bool) : Guess D Q :=
  (fun p => b p,fun p => a p)

def fromLeft (D Q : Finset α) (a : α → Bool) (z : Guess D Q) : View Q :=
  fun p => if h : p.val∈D then a p else z.1 ⟨p,mem_sdiff.mpr ⟨p.property,h⟩⟩

def fromRight (D Q : Finset α) (b : α → Bool) (z : Guess D Q) : Outside Q :=
  fun p => if h : p.val∈D then z.2 ⟨p,mem_sdiff.mpr ⟨h,p.property⟩⟩ else b p

def leftOK (D Q : Finset α) (a : α → Bool) (z : Guess D Q) := z.2=readLeft (D \ Q) a
def rightOK (D Q : Finset α) (b : α → Bool) (z : Guess D Q) := z.1=readLeft (Q \ D) b

private theorem unique_guess (D Q : Finset α) (a b : α → Bool) (z : Guess D Q)
    (hl : leftOK D Q a z) (hr : rightOK D Q b z) : z=actual D Q a b := Prod.ext hr hl

private theorem left_read (D Q : Finset α) (a b : α → Bool) :
    fromLeft D Q a (actual D Q a b)=readLeft Q (mergeBits D a b) := by
  funext p
  by_cases h : p.val∈D <;> simp [fromLeft,actual,readLeft,mergeBits,h]

private theorem right_read (D Q : Finset α) (a b : α → Bool) :
    fromRight D Q b (actual D Q a b)=readRight Q (mergeBits D a b) := by
  funext p
  by_cases h : p.val∈D <;> simp [fromRight,actual,readRight,mergeBits,h]

noncomputable def leftWeight (D Q : Finset α) (f : View Q → ℚ) (a : α → Bool) (z : Guess D Q) : ℚ := by
  classical exact if leftOK D Q a z then f (fromLeft D Q a z) else 0

noncomputable def rightWeight (D Q : Finset α) (f : Outside Q → ℚ) (b : α → Bool) (z : Guess D Q) : ℚ := by
  classical exact if rightOK D Q b z then f (fromRight D Q b z) else 0

theorem expand (D Q : Finset α) (f : View Q → ℚ) (h : Outside Q → ℚ) (a b : α → Bool) :
    f (readLeft Q (mergeBits D a b))*h (readRight Q (mergeBits D a b)) =
      ∑ z,leftWeight D Q f a z*rightWeight D Q h b z := by
  classical
  symm
  rw [Finset.sum_eq_single (actual D Q a b)]
  · rw [leftWeight,rightWeight,ite_eq_left (show leftOK D Q a (actual D Q a b) from rfl),
      ite_eq_left (show rightOK D Q b (actual D Q a b) from rfl),left_read,right_read]
  · intro z _ ne
    by_cases l : leftOK D Q a z
    · have r : ¬rightOK D Q b z := fun hr => ne (unique_guess D Q a b z l hr)
      simp [rightWeight,r]
    · simp [leftWeight,l]
  · simp

def leftAccept (D Q : Finset α) (f : View Q → Prop) (a : α → Bool) (z : Guess D Q) :=
  leftOK D Q a z ∧ f (fromLeft D Q a z)
def rightAccept (D Q : Finset α) (f : Outside Q → Prop) (b : α → Bool) (z : Guess D Q) :=
  rightOK D Q b z ∧ f (fromRight D Q b z)

theorem accept (D Q : Finset α) (f : View Q → Prop) (h : Outside Q → Prop) (a b : α → Bool) :
    (f (readLeft Q (mergeBits D a b)) ∧ h (readRight Q (mergeBits D a b))) ↔
      ∃ z,leftAccept D Q f a z ∧ rightAccept D Q h b z := by
  constructor
  · rintro ⟨l,r⟩
    exact ⟨actual D Q a b,⟨rfl,left_read D Q a b ▸ l⟩,⟨rfl,right_read D Q a b ▸ r⟩⟩
  · rintro ⟨z,⟨hl,l⟩,⟨hr,r⟩⟩
    obtain rfl := unique_guess D Q a b z hl hr
    exact ⟨left_read D Q a b ▸ l,right_read D Q a b ▸ r⟩


end D5.S3.Geometry.AngularReadouts.KleinOctantSATCutReassignment
