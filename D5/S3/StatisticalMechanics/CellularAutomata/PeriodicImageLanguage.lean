/- GID: D5/S3/StatisticalMechanics/CellularAutomata/PeriodicImageLanguage
   generality: G
   mirror-B: D5/B/S3/StatisticalMechanics/CellularAutomata/PeriodicImageLanguage
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Compares finite image word counts on a periodic ring and the integer line. -/

import D5.S3.StatisticalMechanics.CellularAutomata.Rule110.PeriodicColumns
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Set.Finite.Basic

namespace D5.S3.StatisticalMechanics.CellularAutomata.PeriodicImageLanguage

open _root_.Rule110PeriodicColumns (next prev)

variable {Alphabet : Type} (rule : Alphabet → Alphabet → Alphabet → Alphabet)

def ringStep {n : Nat} (source : Fin (n + 1) → Alphabet) (i : Fin (n + 1)) :
    Alphabet :=
  rule (source (prev i)) (source i) (source (next i))

def lineWord {n : Nat} (source : Int → Alphabet) (i : Fin n) : Alphabet :=
  rule (source ((i.val : Int) - 1)) (source i.val) (source ((i.val : Int) + 1))

/-- Remove the first and last output cells of a ring word. -/
def interior {n : Nat} (row : Fin (n + 2) → Alphabet) (i : Fin n) : Alphabet :=
  row ⟨i.val + 1, by omega⟩

/-- Every output of a nonempty ring is realized as a word on the integer line. -/
theorem ring_image_subset_line_words (n : Nat) :
    Set.range (ringStep rule (n := n)) ⊆ Set.range (lineWord rule (n := n + 1)) := by
  rintro word ⟨source, rfl⟩
  let lift (j : Int) : Alphabet :=
    source ⟨(j % (n + 1 : Nat)).toNat, by
      have hpos : (0 : Int) < ((n + 1 : Nat) : Int) := by omega
      have hlow := Int.emod_nonneg j (Int.ne_of_gt hpos)
      have hhigh := Int.emod_lt_of_pos j hpos
      omega⟩
  refine ⟨lift, ?_⟩
  funext i
  have hL : lift ((i.val : Int) - 1) = source (prev i) := by
    unfold lift
    apply congrArg source
    apply Fin.ext
    change ((i.val - (1 : Int)) % ((n + 1 : Nat) : Int)).toNat = (i.val + n) % (n + 1)
    rw [← Int.add_emod_right]
    have h : (i.val : Int) - 1 + ((n + 1 : Nat) : Int) = ((i.val + n : Nat) : Int) := by omega
    rw [h, ← Int.natCast_emod, Int.toNat_natCast]
  have hC : lift i.val = source i := by
    unfold lift
    apply congrArg source
    apply Fin.ext
    change ((i.val : Int) % ((n + 1 : Nat) : Int)).toNat = i.val
    rw [← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt i.isLt]
  have hR : lift ((i.val : Int) + 1) = source (next i) := by
    unfold lift
    apply congrArg source
    apply Fin.ext
    change (((i.val + 1 : Nat) : Int) % ((n + 1 : Nat) : Int)).toNat = (i.val + 1) % (n + 1)
    rw [← Int.natCast_emod, Int.toNat_natCast]
  simp [lineWord, ringStep, hL, hC, hR]

/-- A line word occurs exactly when it is the interior of a ring output with two extra cells. -/
theorem line_words_eq_ring_interior (n : Nat) :
    Set.range (lineWord rule (n := n)) =
      interior (n := n) '' Set.range (ringStep rule (n := n + 1)) := by
  have hL (i : Fin n) :
      prev (⟨i.val + 1, by omega⟩ : Fin (n + 2)) = ⟨i.val, by omega⟩ := by
    apply Fin.ext
    change (i.val + 1 + (n + 1)) % (n + 2) = i.val
    rw [show i.val + 1 + (n + 1) = i.val + (n + 2) by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  have hR (i : Fin n) :
      next (⟨i.val + 1, by omega⟩ : Fin (n + 2)) = ⟨i.val + 2, by omega⟩ := by
    apply Fin.ext
    change (i.val + 1 + 1) % (n + 2) = i.val + 2
    rw [show i.val + 1 + 1 = i.val + 2 by omega, Nat.mod_eq_of_lt (by omega)]
  ext word
  constructor
  · rintro ⟨source, rfl⟩
    let restrict (j : Fin (n + 2)) := source ((j.val : Int) - 1)
    refine ⟨ringStep rule restrict, ⟨restrict, rfl⟩, ?_⟩
    funext i
    simp [lineWord, interior, ringStep, hL, hR, restrict]
    rw [show (i.val : Int) + 2 - 1 = (i.val : Int) + 1 by omega]
  · rintro ⟨_, ⟨source, rfl⟩, rfl⟩
    let extend (j : Int) : Alphabet :=
      if h : 0 ≤ j + 1 ∧ j + 1 < (n : Int) + 2 then
        source ⟨(j + 1).toNat, by omega⟩
      else source 0
    refine ⟨extend, ?_⟩
    funext i
    have atIndex (j : Fin (n + 2)) : extend ((j.val : Int) - 1) = source j := by
      simp [extend, show (j.val : Int) < (n : Int) + 2 by exact_mod_cast j.isLt]
    simp [lineWord, interior, ringStep, hL, hR, ← atIndex]
    rw [show (i.val : Int) + 2 - 1 = (i.val : Int) + 1 by omega]

/-- For a finite alphabet, the line image count at length n + 1 lies between
the periodic image counts at lengths n + 1 and n + 3. -/
theorem ring_line_image_card_bounds [Finite Alphabet] (n : Nat) :
    let pad := fun (lengthIndex : Nat) => lengthIndex + 2
    Nat.card (Set.range (ringStep rule (n := n))) ≤
        Nat.card (Set.range (lineWord rule (n := n + 1))) ∧
      Nat.card (Set.range (lineWord rule (n := n + 1))) ≤
        Nat.card (Set.range (ringStep rule (n := pad n))) := by
  dsimp only
  refine ⟨Nat.card_le_card_of_injective (Set.inclusion (ring_image_subset_line_words rule n))
    (Set.inclusion_injective _), ?_⟩
  rw [line_words_eq_ring_interior]
  exact Nat.card_le_card_of_surjective _ (Set.surjective_mapsTo_image_restrict _ _)

end D5.S3.StatisticalMechanics.CellularAutomata.PeriodicImageLanguage
