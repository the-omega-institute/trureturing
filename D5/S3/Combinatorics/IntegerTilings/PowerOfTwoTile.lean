/- GID: D5/S3/Combinatorics/IntegerTilings/PowerOfTwoTile
   generality: I
   mirror-B: D5/B/S3/Combinatorics/IntegerTilings/PowerOfTwoTile
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/IntegerTilings/PowerOfTwoTile.claim; result=D5/S3/Combinatorics/IntegerTilings/PowerOfTwoTile.result; claim=D5/S3/Combinatorics/IntegerTilings/PowerOfTwoTile.claim
   digest: Powers of two admit a three-element translational tile of the integers. -/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Basic

/-!
# An integer tile among the powers of two

The tile {1, 4, 16} and the translations congruent to 0, 1, or 2 modulo 9
refute the size restriction in Benjamini, Kozma and Tzalik's Question 9.
-/

namespace D5.S3.Combinatorics.IntegerTilings.PowerOfTwoTile

/-- Every integer has a unique representation as an element of the tile plus a
translation. Once the tile element is fixed, the translation is determined. -/
def Tiles (S : Finset ℤ) : Prop :=
  ∃ T : Set ℤ, ∀ x : ℤ, ∃ s : ℤ, (s ∈ S ∧ x - s ∈ T) ∧
    ∀ u : ℤ, (u ∈ S ∧ x - u ∈ T) → u = s

/-- The affirmative answer to the size question in Question 9 of Benjamini,
Kozma and Tzalik, DOI 10.37236/14513, page 6. -/
def claim : Prop :=
  ∀ (n : ℕ) (S : Finset ℤ),
    (∀ s ∈ S, ∃ i : ℕ, i ≤ n ∧ s = (2 : ℤ) ^ i) →
    Tiles S → S.card = 1 ∨ S.card = 2

private theorem tile : Tiles ({1, 4, 16} : Finset ℤ) := by
  refine ⟨{t | t % 9 < 3}, ?_⟩
  intro x
  simp only [Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton]
  have residueCases : x % 9 = 0 ∨ 1 ≤ x % 9 ∧ x % 9 ≤ 3 ∨
      4 ≤ x % 9 ∧ x % 9 ≤ 6 ∨ 7 ≤ x % 9 := by omega
  have shift (s : ℤ) : (x - s) % 9 = (x % 9 - s) % 9 := by omega
  simp only [shift]
  rcases residueCases with h | h | h | h
  · refine ⟨16, ⟨by decide, by omega⟩, ?_⟩
    rintro u ⟨rfl | rfl | rfl, hu⟩ <;> omega
  · refine ⟨1, ⟨by decide, by omega⟩, ?_⟩
    rintro u ⟨rfl | rfl | rfl, hu⟩ <;> omega
  · refine ⟨4, ⟨by decide, by omega⟩, ?_⟩
    rintro u ⟨rfl | rfl | rfl, hu⟩ <;> omega
  · refine ⟨16, ⟨by decide, by omega⟩, ?_⟩
    rintro u ⟨rfl | rfl | rfl, hu⟩ <;> omega

/-- The tile {1, 4, 16} refutes the affirmative answer at cutoff 4. -/
theorem result : ¬ claim := by
  intro h
  let S : Finset ℤ := {1, 4, 16}
  have powers : ∀ s ∈ S, ∃ i : ℕ, i ≤ 4 ∧ s = (2 : ℤ) ^ i := by
    intro s hs
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨4, by decide, by decide⟩
  have card : S.card = 3 := by decide
  have small := h 4 S powers tile
  omega

end D5.S3.Combinatorics.IntegerTilings.PowerOfTwoTile
