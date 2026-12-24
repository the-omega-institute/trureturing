/- GID: D5/S3/Combinatorics/CrosswordGrid/LewisWonConjecture24/Definitions
   generality: I
   mirror-B: none(waiver:covered-by-lewis-won-conjecture-2-4-blueprint)
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Board size, centered diagonal, reference count and maximal placement ratio. -/

import D5.S3.Combinatorics.CrosswordRookCountsDefs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Factorial.Basic

/-! The black-cell count, centered board, and extremal ratio from Conjecture 2.4. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24

open D5.S3.Combinatorics.CrosswordRookCounts
open scoped Nat

variable {n : ℕ}

/-- The number of black cells of the board with white cells `W`. -/
noncomputable def blackCount (W : Finset (Cell n)) : ℕ := Wᶜ.card

def InBand (l k : ℕ) {n : ℕ} (i : Fin n) : Prop :=
  l ≤ i.val ∧ i.val < l + k

/-- The white cells when the black diagonal starts at index `l`. -/
noncomputable def diagonal (n l k : ℕ) : Finset (Cell n) := by
  classical
  exact Finset.univ.filter fun c => ¬ (c.1 = c.2 ∧ InBand l k c.1)

def centralLeft (n k : ℕ) : ℕ := (n - k) / 2

def centralRight (n k : ℕ) : ℕ := n - (centralLeft n k + k)

noncomputable def centeredDiagonal (n k : ℕ) : Finset (Cell n) :=
  diagonal n (centralLeft n k) k

/-- The reference count in the sparse-rook bound. -/
def centeredScale (n k : ℕ) : ℝ := ((n : ℝ) / 2) ^ (4 * k) * (n - 3 * k)!

/-- Boards are represented by their white cells. -/
def boards (n k : ℕ) : Finset (Finset (Cell n)) :=
  Finset.univ.filter fun W => blackCount W = k

/-- Maximum complete placement count. The finite supremum is zero for an empty family. -/
def M (n k : ℕ) : ℕ := (boards n k).sup rookCount

def maxRatio (n k : ℕ) : ℝ := (M n k : ℝ) / centeredScale n k

def centeredRatio (n k : ℕ) : ℝ := (rookCount (centeredDiagonal n k) : ℝ) / centeredScale n k

def quadraticScale (n k : ℕ) : ℝ := (k : ℝ)^2 / n

def cubicScale (n k : ℕ) : ℝ := (k : ℝ)^3 / (n : ℝ)^2

end D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24
