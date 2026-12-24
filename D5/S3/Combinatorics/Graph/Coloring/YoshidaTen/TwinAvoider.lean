/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/TwinAvoider
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/EightVertices/Target38/Lower.lower_bound; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/EightVertices/Target38/Lower.lower_bound
   digest: Avoidance in a host follows from exclusion of all capacity-respecting class placements. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaRamseyBounds
import Mathlib.Algebra.BigOperators.Fin

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaSeven.ChainWitness

/-- A placement into vertex classes must fit their capacities. -/
def classCount {t k : Nat} (assignment : Fin t → Fin k) (c : Fin k) : Nat :=
  ((Finset.univ : Finset (Fin t)).filter (fun v => assignment v = c)).card

def ClassPlacement {t k : Nat} (E : Edges t) (capacity : Fin k → Nat)
    (color : Fin k → Fin k → Bool) (b : Bool) (assignment : Fin t → Fin k) : Prop :=
  (∀ c, classCount assignment c ≤ capacity c) ∧
    (∀ i, color (assignment (E i).1) (assignment (E i).2) = b)

instance {t k : Nat} (E : Edges t) (capacity : Fin k → Nat)
    (color : Fin k → Fin k → Bool) (b : Bool) (assignment : Fin t → Fin k) :
    Decidable (ClassPlacement E capacity color b assignment) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- If colors factor through the classes on distinct vertices, every injective
monochromatic copy yields a monochromatic class placement within capacity. -/
theorem twin_avoider_sound {t n k : Nat} {E : Edges t} {mask : Nat}
    (hne : ∀ i, (E i).1 ≠ (E i).2) (classes : Fin n → Fin k)
    (capacity : Fin k → Nat) (color : Fin k → Fin k → Bool)
    (sizes : ∀ c, classCount classes c = capacity c)
    (colors : ∀ a b : Fin n, a ≠ b → packedColoring n mask s(a,b) = color (classes a) (classes b))
    {b : Bool} (checked : ∀ assignment, ¬ ClassPlacement E capacity color b assignment)
    (f : Fin t ↪ Fin n) : ¬ ∀ i, packedColoring n mask (placed E f i) = b := by
  intro mono
  apply checked (classes ∘ f)
  constructor
  · intro c
    rw [← sizes c]
    apply Finset.card_le_card_of_injOn f
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    · intro i _ j _ hij
      exact f.injective hij
  · intro i
    exact (colors _ _ (fun h => hne i (f.injective h))).symm.trans (mono i)

def rejectsClass {t : Nat} (E : Edges t) (capacity : Fin 2 → Nat)
    (color : Fin 2 → Fin 2 → Bool) (b : Bool) (i : Nat) : Bool :=
  if hi : i < 2 ^ t then
    !decide (ClassPlacement E capacity color b (finFunctionFinEquiv.symm ⟨i, hi⟩))
  else true

theorem rejectsClass_sound {t : Nat} {E : Edges t} {capacity : Fin 2 → Nat}
    {color : Fin 2 → Fin 2 → Bool} {b : Bool}
    (checked : ∀ i < 2 ^ t, rejectsClass E capacity color b i = true)
    (assignment : Fin t → Fin 2) : ¬ ClassPlacement E capacity color b assignment := by
  let code : Fin (2 ^ t) := finFunctionFinEquiv assignment
  have h := checked code.val code.isLt
  unfold rejectsClass at h
  rw [dif_pos code.isLt] at h
  change (!decide (ClassPlacement E capacity color b (finFunctionFinEquiv.symm code))) = true at h
  rw [show finFunctionFinEquiv.symm code = assignment from Equiv.symm_apply_apply _ _] at h
  intro valid
  simp [valid] at h

set_option linter.style.longLine.maxLineLength 238

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen
