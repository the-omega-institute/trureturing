/- GID: D5/S3/Combinatorics/Compositions/BlecherRealRayCorner
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Compositions/BlecherRealRayCorner
   mirror-E: none(waiver:symbolic-composition-proof)
   anchors: [lake/module/D5.S3.Combinatorics.Compositions.BlecherIllumination]
   utility: none
   digest: Real northwest-ray clearance and its exact lattice-corner criterion. -/

import D5.S3.Combinatorics.Compositions.BlecherIllumination
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Real northwest rays for Blecher–Knopfmacher–Mays Conjecture 32

Trace the ray toward the sun from the point being tested. The direction is
`(-1, 1)` and the parameter is strictly positive. A cell blocks the ray when
it enters the open interior of that unit square. A boundary contact can graze
the cell, and another cell along the same ray can still block it.
-/

namespace BlecherIllumination

variable {n : ℕ}

/-- The real northwest ray through `(x,y)` misses every occupied open unit square. -/
def NwRayVisible (c : Composition n) (x y : ℝ) : Prop :=
  ¬ ∃ (i b : ℕ) (t : ℝ), i < c.length ∧ b < height c i ∧ 0 < t ∧
    (i : ℝ) < x - t ∧ x - t < (i : ℝ) + 1 ∧
    (b : ℝ) < y + t ∧ y + t < (b : ℝ) + 1

/-- For a ray starting at nonnegative height, each column it can reach is
cleared if the ray is at or above its top when it reaches its right boundary
or if the starting point is already at or above its top. -/
theorem nwRayVisible_iff_column_clearance (c : Composition n) {x y : ℝ} (hy : 0 ≤ y) :
    NwRayVisible c x y ↔
      ∀ i < c.length, (i : ℝ) < x →
        ((skewHeight c i + 1 : ℕ) : ℝ) ≤ x + y ∨ (height c i : ℝ) ≤ y := by
  constructor
  · intro h i hi hix
    by_contra hclear
    have hcut : x + y < ((skewHeight c i + 1 : ℕ) : ℝ) :=
      lt_of_not_ge (fun hle => hclear (Or.inl hle))
    have hbelow : y < (height c i : ℝ) :=
      lt_of_not_ge (fun hle => hclear (Or.inr hle))
    simp only [skewHeight, Nat.cast_add, Nat.cast_one] at hcut
    let entry : ℝ := max 0 (x - ((i : ℝ) + 1))
    have hEntryNonneg : 0 ≤ entry := le_max_left _ _
    have hEntryRight : x - ((i : ℝ) + 1) ≤ entry := le_max_right _ _
    have hEntryLeft : entry < x - (i : ℝ) := by
      change max 0 (x - ((i : ℝ) + 1)) < x - (i : ℝ)
      exact max_lt_iff.mpr ⟨by linarith only [hix], by linarith⟩
    have hStartNonneg : 0 ≤ y + entry := add_nonneg hy hEntryNonneg
    have hStartBelow : y + entry < (height c i : ℝ) := by
      dsimp only [entry]
      by_cases hside : x - ((i : ℝ) + 1) ≤ 0
      · rw [max_eq_left hside]
        linarith only [hbelow]
      · rw [max_eq_right (le_of_not_ge hside)]
        linarith only [hcut]
    let b : ℕ := Nat.floor (y + entry)
    have hb : b < height c i := (Nat.floor_lt hStartNonneg).mpr hStartBelow
    have hRowLower : (b : ℝ) ≤ y + entry := Nat.floor_le hStartNonneg
    have hRowUpper : y + entry < (b : ℝ) + 1 := Nat.lt_floor_add_one _
    -- Move left and up far enough to enter the square, but stay inside its row and column.
    let room : ℝ := min (x - (i : ℝ) - entry) ((b : ℝ) + 1 - y - entry)
    have hRoom : 0 < room :=
      lt_min (by linarith only [hEntryLeft]) (by linarith only [hRowUpper])
    let δ : ℝ := room / 2
    have hδPos : 0 < δ := div_pos hRoom (by norm_num)
    have hδRoom : δ < room := by
      dsimp only [δ]
      linarith only [hRoom]
    have hδLeft : δ < x - (i : ℝ) - entry := hδRoom.trans_le (min_le_left _ _)
    have hδUpper : δ < (b : ℝ) + 1 - y - entry := hδRoom.trans_le (min_le_right _ _)
    exact h ⟨i, b, entry + δ, hi, hb, by linarith only [hEntryNonneg, hδPos],
      by linarith only [hδLeft], by linarith only [hEntryRight, hδPos],
      by linarith only [hRowLower, hδPos], by linarith only [hδUpper]⟩
  · intro h
    rintro ⟨i, b, t, hi, hb, ht, hleft, hright, _, htop⟩
    have hRowTop : (b : ℝ) + 1 ≤ (height c i : ℝ) := by
      exact_mod_cast (show b + 1 ≤ height c i from hb)
    rcases h i hi (by linarith only [hleft, ht]) with hcut | hbelow
    · simp only [skewHeight, Nat.cast_add, Nat.cast_one] at hcut
      linarith only [hcut, hright, htop, hRowTop]
    · linarith only [hbelow, ht, htop, hRowTop]

/-- At an integral abscissa `x`, every reached column is wholly to the west. -/
private theorem nwRayVisible_at_nat_x_iff (c : Composition n) {x : ℕ} (hx : x ≤ c.length)
    {y : ℝ} (hy : 0 ≤ y) :
    NwRayVisible c (x : ℝ) y ↔
      ∀ i < x, ((skewHeight c i + 1 : ℕ) : ℝ) ≤ (x : ℝ) + y := by
  rw [nwRayVisible_iff_column_clearance c hy]
  constructor
  · intro h i hi
    have hix : (i : ℝ) < (x : ℝ) := by exact_mod_cast hi
    rcases h i (lt_of_lt_of_le hi hx) hix with hcut | htop
    · exact hcut
    · have hRight : (i : ℝ) + 1 ≤ (x : ℝ) := by
        exact_mod_cast (show i + 1 ≤ x from hi)
      simp only [skewHeight, Nat.cast_add, Nat.cast_one]
      linarith only [hRight, htop]
  · intro h i _ hix
    have hi : i < x := by exact_mod_cast hix
    exact Or.inl (h i hi)

/-- The lattice corner predicate expressed by the cutoff for each predecessor column. -/
theorem cornerLit_iff_predecessor_cutoff (c : Composition n) (x y : ℕ) :
    CornerLit c x y ↔ ∀ i < x, skewHeight c i + 1 ≤ x + y := by
  change ((if x = 0 then 0 else prefixMax c x + 1 - x) ≤ y) ↔ _
  by_cases hx : x = 0
  · subst x
    simp
  · rw [ite_eq_right hx]
    have hsub : prefixMax c x + 1 - x ≤ y ↔ prefixMax c x + 1 ≤ x + y := by omega
    rw [hsub]
    constructor
    · intro h i hi
      have hmax : skewHeight c i ≤ prefixMax c x :=
        Finset.le_sup (f := skewHeight c) (Finset.mem_range.mpr hi)
      omega
    · intro h
      have hmax : prefixMax c x ≤ x + y - 1 := by
        unfold prefixMax
        apply Finset.sup_le
        intro i hi
        have hcut := h i (Finset.mem_range.mp hi)
        omega
      omega

/-- Real northwest visibility at every lattice corner of the bargraph. -/
theorem nwRayVisible_iff_cornerLit (c : Composition n) (x y : ℕ) (hx : x ≤ c.length) :
    NwRayVisible c (x : ℝ) (y : ℝ) ↔ CornerLit c x y := by
  rw [nwRayVisible_at_nat_x_iff c hx (Nat.cast_nonneg y),
    cornerLit_iff_predecessor_cutoff c x y]
  constructor
  · intro h i hi
    exact_mod_cast h i hi
  · intro h i hi
    exact_mod_cast h i hi

end BlecherIllumination
