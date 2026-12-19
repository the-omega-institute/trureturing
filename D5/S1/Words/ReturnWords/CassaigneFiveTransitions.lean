/- GID: D5/S1/Words/ReturnWords/CassaigneFiveTransitions
   generality: G
   mirror-B: D5/B/S1/Words/ReturnWords/CassaigneFiveTransitions
   mirror-E: none(waiver:pure-word-combinatorics)
   anchors: []
   utility: none
   digest: Nine deletions violate the positive-scale return-gap rows. -/
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Induction
import Mathlib.Tactic.LinearCombination

/-! Homogeneous gap rows, their forbidden patterns and the nine-step obstruction. -/

namespace D5.S1.Words.ReturnWords.CassaigneFiveTransitions

section Rows

inductive Deletion where
  | first
  | second
  | third
  deriving DecidableEq

structure Level (R : Type*) where
  scale : R
  first : R
  second : R
  third : R

abbrev Level.total {R : Type*} [Add R] (x : Level R) : R :=
  x.first + x.second + x.third

variable {R : Type*} [Ring R] [LinearOrder R]

/-- The three future gaps at one level and their total bound. -/
structure Level.Bounds (x : Level R) : Prop where
  firstLower : x.scale ≤ x.first
  firstUpper : x.first ≤ 2 * x.scale
  secondLower : x.scale ≤ x.second
  secondUpper : x.second ≤ 2 * x.scale
  thirdLower : x.scale ≤ x.third
  thirdUpper : x.third ≤ 2 * x.scale
  totalUpper : x.total ≤ 4 * x.scale

/-- The time bounds, mergers and one-step predecessor survival. -/
structure Step (d : Deletion) (x y : Level R) : Prop where
  timeLower : x.scale ≤ y.scale
  timeUpper : y.scale ≤ 2 * x.scale
  deletionRows :
    match d with
    | .first => y.first = x.first + x.second ∧ y.second = x.third ∧
        x.total + y.scale ≤ 5 * x.scale
    | .second => y.first = x.first ∧ y.second = x.second + x.third ∧
        x.total + y.scale ≤ 5 * x.scale
    | .third => y.first = x.first ∧ y.second = x.second ∧ x.third + x.scale ≤ y.third

/-- One level per digit and the terminal level. The inequalities use a common
initial scale within each finite segment. -/
structure LocalRows (word : List Deletion) (level : ℕ → Level R) : Prop where
  bounds : ∀ i ≤ word.length, (level i).Bounds
  step : ∀ i d, word[i]? = some d → Step d (level i) (level (i + 1))

/-- The extra row records the same predecessor surviving twice inside every 212. -/
structure Rows (word : List Deletion) (level : ℕ → Level R) : Prop
    extends LocalRows word level where
  twiceSurvival : ∀ i, word[i]? = some .second → word[i + 1]? = some .first →
    word[i + 2]? = some .second →
    (level (i + 1)).total + (level (i + 3)).scale ≤ 5 * (level (i + 1)).scale

private theorem LocalRows.initial_le_scale {word : List Deletion} {level : ℕ → Level R}
    (h : LocalRows word level) (i : ℕ) (hi : i ≤ word.length) :
    (level 0).scale ≤ (level i).scale := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    have hlt : i < word.length := by omega
    have hs := h.step i word[i] (List.getElem?_eq_getElem hlt)
    exact (ih (by omega)).trans hs.timeLower

private theorem getElem?_shift {word front back : List Deletion} {i : ℕ} {d : Deletion}
    (h : word[i]? = some d) :
    (front ++ word ++ back)[front.length + i]? = some d := by
  have hi : i < word.length := List.getElem?_eq_some_iff.mp h |>.choose
  rw [List.append_assoc, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, List.getElem?_append_left hi]
  exact h

/-- Restrict every row, including the terminal bounds and twice-survival rows,
to a contiguous block of transitions. -/
private theorem Rows.restrict {word front back : List Deletion} {level : ℕ → Level R}
    (h : Rows (front ++ word ++ back) level) :
    Rows word (fun i => level (front.length + i)) where
  bounds i hi := h.bounds _ (by simp only [List.length_append]; omega)
  step i d hd := by
    simpa only [Nat.add_assoc] using h.step (front.length + i) d (getElem?_shift hd)
  twiceSurvival i h0 h1 h2 := by
    apply h.twiceSurvival (front.length + i) (getElem?_shift h0)
    · simpa only [Nat.add_assoc] using getElem?_shift (front := front) (back := back) h1
    · simpa only [Nat.add_assoc] using getElem?_shift (front := front) (back := back) h2

end Rows

section Exclusions

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

private theorem exclude33 {level : ℕ → Level R}
    (h : Rows [.third, .third] level) (hp : 0 < (level 0).scale) : False := by
  have b0 := h.bounds 0 (by decide)
  have b1 := h.bounds 1 (by decide)
  have b2 := h.bounds 2 (by decide)
  have t0 := h.step 0 .third rfl
  have t1 := h.step 1 .third rfl
  have hc : 1 * (level 0).scale ≤ 0 := by
    linear_combination
      8 * b0.thirdLower + 4 * b2.firstLower + 4 * b2.secondLower + 4 * b2.thirdUpper
      + 3 * t0.deletionRows.1 + 3 * t0.deletionRows.2.1 + 4 * t1.deletionRows.1
      + 4 * t1.deletionRows.2.1 + 5 * t0.deletionRows.2.2 + 4 * t1.deletionRows.2.2
      + 3 * b0.totalUpper + b1.totalUpper
  exact (not_le_of_gt (mul_pos (by positivity) hp)) hc

private theorem exclude111 {level : ℕ → Level R}
    (h : Rows [.first, .first, .first] level) (hp : 0 < (level 0).scale) : False := by
  have b0 := h.bounds 0 (by decide)
  have b1 := h.bounds 1 (by decide)
  have b2 := h.bounds 2 (by decide)
  have b3 := h.bounds 3 (by decide)
  have t0 := h.step 0 .first rfl
  have t1 := h.step 1 .first rfl
  have t2 := h.step 2 .first rfl
  have hc : 2 * (level 0).scale ≤ 0 := by
    linear_combination
      11 * b0.firstLower + 11 * b0.secondLower + 11 * b1.secondLower + 7 * b2.secondLower
      + 2 * b3.firstUpper + 2 * b3.secondLower + 4 * t0.deletionRows.2.1 + 3 * t1.deletionRows.2.1
      + 2 * t2.deletionRows.2.1 - 7 * t0.deletionRows.1 - 4 * t1.deletionRows.1
      - 2 * t2.deletionRows.1 + 4 * t0.deletionRows.2.2 + 3 * t1.deletionRows.2.2
      + 2 * t2.deletionRows.2.2
  exact (not_le_of_gt (mul_pos (by positivity) hp)) hc

private theorem exclude113 {level : ℕ → Level R}
    (h : Rows [.first, .first, .third] level) (hp : 0 < (level 0).scale) : False := by
  have b0 := h.bounds 0 (by decide)
  have b1 := h.bounds 1 (by decide)
  have b2 := h.bounds 2 (by decide)
  have b3 := h.bounds 3 (by decide)
  have t0 := h.step 0 .first rfl
  have t1 := h.step 1 .first rfl
  have t2 := h.step 2 .third rfl
  have hc : 7 * (level 0).scale ≤ 0 := by
    linear_combination
      51 * b0.firstLower + 51 * b0.secondLower + 51 * b1.secondLower + 18 * b2.thirdLower
      + 32 * b3.secondLower + 19 * t0.deletionRows.2.1 + 14 * t1.deletionRows.2.1
      - 8 * t2.deletionRows.1 + 24 * t2.deletionRows.2.1 - 32 * t0.deletionRows.1
      - 18 * t1.deletionRows.1 + 8 * t2.deletionRows.2.2 + 10 * b2.totalUpper + 8 * b3.totalUpper
      + 19 * t0.deletionRows.2.2 + 14 * t1.deletionRows.2.2
  exact (not_le_of_gt (mul_pos (by positivity) hp)) hc

private theorem exclude211 {level : ℕ → Level R}
    (h : Rows [.second, .first, .first] level) (hp : 0 < (level 0).scale) : False := by
  have b0 := h.bounds 0 (by decide)
  have b1 := h.bounds 1 (by decide)
  have b2 := h.bounds 2 (by decide)
  have b3 := h.bounds 3 (by decide)
  have t0 := h.step 0 .second rfl
  have t1 := h.step 1 .first rfl
  have t2 := h.step 2 .first rfl
  have hc : 2 * (level 0).scale ≤ 0 := by
    linear_combination
      11 * b0.secondLower + 11 * b0.thirdLower + 11 * b1.firstLower + 7 * b2.secondLower
      + 4 * b3.secondLower + 2 * b3.thirdLower + 4 * t0.deletionRows.1 + 3 * t1.deletionRows.2.1
      + 2 * t2.deletionRows.2.1 - 7 * t0.deletionRows.2.1 - 4 * t1.deletionRows.1
      - 2 * t2.deletionRows.1 + 2 * b3.totalUpper + 4 * t0.deletionRows.2.2
      + 3 * t1.deletionRows.2.2 + 2 * t2.deletionRows.2.2
  exact (not_le_of_gt (mul_pos (by positivity) hp)) hc

private theorem exclude213 {level : ℕ → Level R}
    (h : Rows [.second, .first, .third] level) (hp : 0 < (level 0).scale) : False := by
  have b0 := h.bounds 0 (by decide)
  have b1 := h.bounds 1 (by decide)
  have b2 := h.bounds 2 (by decide)
  have b3 := h.bounds 3 (by decide)
  have t0 := h.step 0 .second rfl
  have t1 := h.step 1 .first rfl
  have t2 := h.step 2 .third rfl
  have hc : 7 * (level 0).scale ≤ 0 := by
    linear_combination
      51 * b0.secondLower + 51 * b0.thirdLower + 51 * b1.firstLower + 18 * b2.thirdLower
      + 32 * b3.secondLower + 19 * t0.deletionRows.1 + 14 * t1.deletionRows.2.1
      - 8 * t2.deletionRows.1 + 24 * t2.deletionRows.2.1 - 32 * t0.deletionRows.2.1
      - 18 * t1.deletionRows.1 + 8 * t2.deletionRows.2.2 + 10 * b2.totalUpper + 8 * b3.totalUpper
      + 19 * t0.deletionRows.2.2 + 14 * t1.deletionRows.2.2
  exact (not_le_of_gt (mul_pos (by positivity) hp)) hc

private theorem exclude221 {level : ℕ → Level R}
    (h : Rows [.second, .second, .first] level) (hp : 0 < (level 0).scale) : False := by
  have b0 := h.bounds 0 (by decide)
  have b1 := h.bounds 1 (by decide)
  have b2 := h.bounds 2 (by decide)
  have b3 := h.bounds 3 (by decide)
  have t0 := h.step 0 .second rfl
  have t1 := h.step 1 .second rfl
  have t2 := h.step 2 .first rfl
  have hc : 10 * (level 0).scale ≤ 0 := by
    linear_combination
      25 * b0.secondLower + 25 * b0.thirdLower + 17 * b1.thirdLower + 25 * b2.firstLower
      + 6 * b3.firstUpper + 6 * b3.secondLower + 8 * t0.deletionRows.1 + 13 * t1.deletionRows.1
      + 6 * t2.deletionRows.2.1 - 17 * t0.deletionRows.2.1 - 12 * t1.deletionRows.2.1
      - 6 * t2.deletionRows.1 + 8 * t0.deletionRows.2.2 + 5 * t1.deletionRows.2.2
      + 6 * t2.deletionRows.2.2
  exact (not_le_of_gt (mul_pos (by positivity) hp)) hc

private theorem exclude222 {level : ℕ → Level R}
    (h : Rows [.second, .second, .second] level) (hp : 0 < (level 0).scale) : False := by
  have b0 := h.bounds 0 (by decide)
  have b1 := h.bounds 1 (by decide)
  have b2 := h.bounds 2 (by decide)
  have b3 := h.bounds 3 (by decide)
  have t0 := h.step 0 .second rfl
  have t1 := h.step 1 .second rfl
  have t2 := h.step 2 .second rfl
  have hc : 4 * (level 0).scale ≤ 0 := by
    linear_combination
      3 * b0.firstUpper + 5 * b0.secondLower + 5 * b0.thirdLower + 5 * b1.thirdLower
      + 4 * b2.thirdLower + 8 * b3.firstLower + 3 * b3.thirdLower + 3 * t0.deletionRows.1
      + 4 * t1.deletionRows.1 + 5 * t2.deletionRows.1 - 5 * t0.deletionRows.2.1
      - 4 * t1.deletionRows.2.1 - 3 * t2.deletionRows.2.1 + 3 * b3.totalUpper
      + t1.deletionRows.2.2 + t2.deletionRows.2.2
  exact (not_le_of_gt (mul_pos (by positivity) hp)) hc

private theorem exclude223 {level : ℕ → Level R}
    (h : Rows [.second, .second, .third] level) (hp : 0 < (level 0).scale) : False := by
  have b0 := h.bounds 0 (by decide)
  have b1 := h.bounds 1 (by decide)
  have b2 := h.bounds 2 (by decide)
  have b3 := h.bounds 3 (by decide)
  have t0 := h.step 0 .second rfl
  have t1 := h.step 1 .second rfl
  have t2 := h.step 2 .third rfl
  have hc : 25 * (level 0).scale ≤ 0 := by
    linear_combination
      60 * b0.secondLower + 60 * b0.thirdLower + 41 * b1.thirdLower + 29 * b2.thirdLower
      + 60 * b3.firstLower + 19 * t0.deletionRows.1 + 31 * t1.deletionRows.1
      + 45 * t2.deletionRows.1 - 15 * t2.deletionRows.2.1 - 41 * t0.deletionRows.2.1
      - 29 * t1.deletionRows.2.1 + 15 * t2.deletionRows.2.2 + 14 * b2.totalUpper
      + 15 * b3.totalUpper + 19 * t0.deletionRows.2.2 + 12 * t1.deletionRows.2.2
  exact (not_le_of_gt (mul_pos (by positivity) hp)) hc

private theorem exclude232 {level : ℕ → Level R}
    (h : Rows [.second, .third, .second] level) (hp : 0 < (level 0).scale) : False := by
  have b0 := h.bounds 0 (by decide)
  have b1 := h.bounds 1 (by decide)
  have b3 := h.bounds 3 (by decide)
  have t0 := h.step 0 .second rfl
  have t1 := h.step 1 .third rfl
  have t2 := h.step 2 .second rfl
  have hc : 1 * (level 0).scale ≤ 0 := by
    linear_combination
      3 * b0.secondLower + 3 * b0.thirdLower + 2 * b1.thirdLower + 2 * b3.firstLower
      + b3.secondUpper + t0.deletionRows.1 + 2 * t1.deletionRows.1 - t1.deletionRows.2.1
      + 2 * t2.deletionRows.1 - 2 * t0.deletionRows.2.1 - t2.deletionRows.2.1
      + t1.deletionRows.2.2 + b1.totalUpper + t0.deletionRows.2.2
  exact (not_le_of_gt (mul_pos (by positivity) hp)) hc

private theorem exclude321 {level : ℕ → Level R}
    (h : Rows [.third, .second, .first] level) (hp : 0 < (level 0).scale) : False := by
  have b0 := h.bounds 0 (by decide)
  have b1 := h.bounds 1 (by decide)
  have b2 := h.bounds 2 (by decide)
  have b3 := h.bounds 3 (by decide)
  have t0 := h.step 0 .third rfl
  have t1 := h.step 1 .second rfl
  have t2 := h.step 2 .first rfl
  have hc : 2 * (level 0).scale ≤ 0 := by
    linear_combination
      4 * b0.firstUpper + 5 * b0.thirdLower + 5 * b1.secondLower + 9 * b2.firstLower
      + 2 * b3.firstUpper + 2 * b3.secondLower + 4 * t0.deletionRows.1 + 5 * t1.deletionRows.1
      + 2 * t2.deletionRows.2.1 - 4 * t1.deletionRows.2.1 - 2 * t2.deletionRows.1
      + 5 * t0.deletionRows.2.2 + t1.deletionRows.2.2 + 2 * t2.deletionRows.2.2
  exact (not_le_of_gt (mul_pos (by positivity) hp)) hc

private theorem exclude322 {level : ℕ → Level R}
    (h : Rows [.third, .second, .second] level) (hp : 0 < (level 0).scale) : False := by
  have b0 := h.bounds 0 (by decide)
  have b1 := h.bounds 1 (by decide)
  have b2 := h.bounds 2 (by decide)
  have b3 := h.bounds 3 (by decide)
  have t0 := h.step 0 .third rfl
  have t1 := h.step 1 .second rfl
  have t2 := h.step 2 .second rfl
  have hc : 35 * (level 0).scale ≤ 0 := by
    linear_combination
      55 * b0.thirdLower + 55 * b1.secondLower + 29 * b2.thirdLower + 34 * b3.firstLower
      + 21 * b3.secondUpper + 15 * t0.deletionRows.1 + 15 * t0.deletionRows.2.1
      + 26 * t1.deletionRows.1 + 34 * t2.deletionRows.1 - 29 * t1.deletionRows.2.1
      - 21 * t2.deletionRows.2.1 + 40 * t0.deletionRows.2.2 + 15 * b0.totalUpper
      + 11 * t1.deletionRows.2.2 + 8 * t2.deletionRows.2.2
  exact (not_le_of_gt (mul_pos (by positivity) hp)) hc

private theorem exclude323 {level : ℕ → Level R}
    (h : Rows [.third, .second, .third] level) (hp : 0 < (level 0).scale) : False := by
  have b0 := h.bounds 0 (by decide)
  have b1 := h.bounds 1 (by decide)
  have b2 := h.bounds 2 (by decide)
  have b3 := h.bounds 3 (by decide)
  have t0 := h.step 0 .third rfl
  have t1 := h.step 1 .second rfl
  have t2 := h.step 2 .third rfl
  have hc : 25 * (level 0).scale ≤ 0 := by
    linear_combination
      60 * b0.thirdLower + 60 * b1.secondLower + 29 * b2.thirdLower + 60 * b3.firstLower
      + 19 * t0.deletionRows.1 + 19 * t0.deletionRows.2.1 + 31 * t1.deletionRows.1
      + 45 * t2.deletionRows.1 - 15 * t2.deletionRows.2.1 - 29 * t1.deletionRows.2.1
      + 41 * t0.deletionRows.2.2 + 15 * t2.deletionRows.2.2 + 19 * b0.totalUpper
      + 14 * b2.totalUpper + 15 * b3.totalUpper + 12 * t1.deletionRows.2.2
  exact (not_le_of_gt (mul_pos (by positivity) hp)) hc

private theorem exclude13112 {level : ℕ → Level R}
    (h : Rows [.first, .third, .first, .first, .second] level) (hp : 0 < (level 0).scale) : False := by
  have b0 := h.bounds 0 (by decide)
  have b1 := h.bounds 1 (by decide)
  have b2 := h.bounds 2 (by decide)
  have b3 := h.bounds 3 (by decide)
  have b4 := h.bounds 4 (by decide)
  have b5 := h.bounds 5 (by decide)
  have t0 := h.step 0 .first rfl
  have t1 := h.step 1 .third rfl
  have t2 := h.step 2 .first rfl
  have t3 := h.step 3 .first rfl
  have t4 := h.step 4 .second rfl
  have hc : 25 * (level 0).scale ≤ 0 := by
    linear_combination
      200 * b0.firstLower + 200 * b0.secondLower + 25 * b1.thirdLower + 200 * b2.secondLower
      + 100 * b3.secondLower + 60 * b4.secondLower + 32 * b4.thirdLower + 8 * b5.thirdLower
      + 75 * t0.deletionRows.2.1 - 100 * t1.deletionRows.1 + 100 * t1.deletionRows.2.1
      + 40 * t2.deletionRows.2.1 + 28 * t3.deletionRows.2.1 - 8 * t4.deletionRows.1
      - 125 * t0.deletionRows.1 - 60 * t2.deletionRows.1 - 32 * t3.deletionRows.1
      - 8 * t4.deletionRows.2.1 + 25 * b1.totalUpper + 8 * b5.totalUpper
      + 75 * t0.deletionRows.2.2 + 40 * t2.deletionRows.2.2 + 28 * t3.deletionRows.2.2
      + 24 * t4.deletionRows.2.2
  exact (not_le_of_gt (mul_pos (by positivity) hp)) hc

private theorem exclude13131 {level : ℕ → Level R}
    (h : Rows [.first, .third, .first, .third, .first] level) (hp : 0 < (level 0).scale) : False := by
  have b0 := h.bounds 0 (by decide)
  have b1 := h.bounds 1 (by decide)
  have b2 := h.bounds 2 (by decide)
  have b3 := h.bounds 3 (by decide)
  have b4 := h.bounds 4 (by decide)
  have b5 := h.bounds 5 (by decide)
  have t0 := h.step 0 .first rfl
  have t1 := h.step 1 .third rfl
  have t2 := h.step 2 .first rfl
  have t3 := h.step 3 .third rfl
  have t4 := h.step 4 .first rfl
  have hc : 25 * (level 0).scale ≤ 0 := by
    linear_combination
      500 * b0.firstLower + 500 * b0.secondLower + 65 * b1.thirdLower + 500 * b2.secondLower
      + 140 * b3.thirdLower + 240 * b4.secondLower + 16 * b5.thirdLower
      + 195 * t0.deletionRows.2.1 - 240 * t1.deletionRows.1 + 260 * t1.deletionRows.2.1
      + 100 * t2.deletionRows.2.1 - 64 * t3.deletionRows.1 + 176 * t3.deletionRows.2.1
      - 16 * t4.deletionRows.2.1 - 305 * t0.deletionRows.1 - 140 * t2.deletionRows.1
      - 16 * t4.deletionRows.1 + 64 * t3.deletionRows.2.2 + 65 * b1.totalUpper
      + 76 * b3.totalUpper + 16 * b5.totalUpper + 195 * t0.deletionRows.2.2
      + 100 * t2.deletionRows.2.2 + 48 * t4.deletionRows.2.2
  exact (not_le_of_gt (mul_pos (by positivity) hp)) hc

private theorem exclude13132 {level : ℕ → Level R}
    (h : Rows [.first, .third, .first, .third, .second] level) (hp : 0 < (level 0).scale) : False := by
  have b0 := h.bounds 0 (by decide)
  have b1 := h.bounds 1 (by decide)
  have b2 := h.bounds 2 (by decide)
  have b3 := h.bounds 3 (by decide)
  have b4 := h.bounds 4 (by decide)
  have b5 := h.bounds 5 (by decide)
  have t0 := h.step 0 .first rfl
  have t1 := h.step 1 .third rfl
  have t2 := h.step 2 .first rfl
  have t3 := h.step 3 .third rfl
  have t4 := h.step 4 .second rfl
  have hc : 25 * (level 0).scale ≤ 0 := by
    linear_combination
      500 * b0.firstLower + 500 * b0.secondLower + 65 * b1.thirdLower + 500 * b2.secondLower
      + 140 * b3.thirdLower + 240 * b4.secondLower + 16 * b5.thirdLower
      + 195 * t0.deletionRows.2.1 - 240 * t1.deletionRows.1 + 260 * t1.deletionRows.2.1
      + 100 * t2.deletionRows.2.1 - 64 * t3.deletionRows.1 + 176 * t3.deletionRows.2.1
      - 16 * t4.deletionRows.1 - 305 * t0.deletionRows.1 - 140 * t2.deletionRows.1
      - 16 * t4.deletionRows.2.1 + 64 * t3.deletionRows.2.2 + 65 * b1.totalUpper
      + 76 * b3.totalUpper + 16 * b5.totalUpper + 195 * t0.deletionRows.2.2
      + 100 * t2.deletionRows.2.2 + 48 * t4.deletionRows.2.2
  exact (not_le_of_gt (mul_pos (by positivity) hp)) hc

private theorem exclude23112 {level : ℕ → Level R}
    (h : Rows [.second, .third, .first, .first, .second] level) (hp : 0 < (level 0).scale) : False := by
  have b0 := h.bounds 0 (by decide)
  have b1 := h.bounds 1 (by decide)
  have b2 := h.bounds 2 (by decide)
  have b3 := h.bounds 3 (by decide)
  have b4 := h.bounds 4 (by decide)
  have b5 := h.bounds 5 (by decide)
  have t0 := h.step 0 .second rfl
  have t1 := h.step 1 .third rfl
  have t2 := h.step 2 .first rfl
  have t3 := h.step 3 .first rfl
  have t4 := h.step 4 .second rfl
  have hc : 25 * (level 0).scale ≤ 0 := by
    linear_combination
      200 * b0.secondLower + 200 * b0.thirdLower + 25 * b1.thirdLower + 200 * b2.firstLower
      + 100 * b3.secondLower + 60 * b4.secondLower + 32 * b4.thirdLower + 8 * b5.thirdLower
      + 75 * t0.deletionRows.1 + 100 * t1.deletionRows.1 - 100 * t1.deletionRows.2.1
      + 40 * t2.deletionRows.2.1 + 28 * t3.deletionRows.2.1 - 8 * t4.deletionRows.1
      - 125 * t0.deletionRows.2.1 - 60 * t2.deletionRows.1 - 32 * t3.deletionRows.1
      - 8 * t4.deletionRows.2.1 + 25 * b1.totalUpper + 8 * b5.totalUpper
      + 75 * t0.deletionRows.2.2 + 40 * t2.deletionRows.2.2 + 28 * t3.deletionRows.2.2
      + 24 * t4.deletionRows.2.2
  exact (not_le_of_gt (mul_pos (by positivity) hp)) hc

private theorem exclude23131 {level : ℕ → Level R}
    (h : Rows [.second, .third, .first, .third, .first] level) (hp : 0 < (level 0).scale) : False := by
  have b0 := h.bounds 0 (by decide)
  have b1 := h.bounds 1 (by decide)
  have b2 := h.bounds 2 (by decide)
  have b3 := h.bounds 3 (by decide)
  have b4 := h.bounds 4 (by decide)
  have b5 := h.bounds 5 (by decide)
  have t0 := h.step 0 .second rfl
  have t1 := h.step 1 .third rfl
  have t2 := h.step 2 .first rfl
  have t3 := h.step 3 .third rfl
  have t4 := h.step 4 .first rfl
  have hc : 25 * (level 0).scale ≤ 0 := by
    linear_combination
      500 * b0.secondLower + 500 * b0.thirdLower + 65 * b1.thirdLower + 500 * b2.firstLower
      + 140 * b3.thirdLower + 240 * b4.secondLower + 16 * b5.thirdLower + 195 * t0.deletionRows.1
      + 260 * t1.deletionRows.1 - 240 * t1.deletionRows.2.1 + 100 * t2.deletionRows.2.1
      - 64 * t3.deletionRows.1 + 176 * t3.deletionRows.2.1 - 16 * t4.deletionRows.2.1
      - 305 * t0.deletionRows.2.1 - 140 * t2.deletionRows.1 - 16 * t4.deletionRows.1
      + 64 * t3.deletionRows.2.2 + 65 * b1.totalUpper + 76 * b3.totalUpper + 16 * b5.totalUpper
      + 195 * t0.deletionRows.2.2 + 100 * t2.deletionRows.2.2 + 48 * t4.deletionRows.2.2
  exact (not_le_of_gt (mul_pos (by positivity) hp)) hc

private theorem exclude23132 {level : ℕ → Level R}
    (h : Rows [.second, .third, .first, .third, .second] level) (hp : 0 < (level 0).scale) : False := by
  have b0 := h.bounds 0 (by decide)
  have b1 := h.bounds 1 (by decide)
  have b2 := h.bounds 2 (by decide)
  have b3 := h.bounds 3 (by decide)
  have b4 := h.bounds 4 (by decide)
  have b5 := h.bounds 5 (by decide)
  have t0 := h.step 0 .second rfl
  have t1 := h.step 1 .third rfl
  have t2 := h.step 2 .first rfl
  have t3 := h.step 3 .third rfl
  have t4 := h.step 4 .second rfl
  have hc : 15 * (level 0).scale ≤ 0 := by
    linear_combination
      300 * b0.secondLower + 300 * b0.thirdLower + 39 * b1.thirdLower + 300 * b2.firstLower
      + 100 * b3.thirdLower + 160 * b4.secondLower + 16 * b5.secondUpper + 117 * t0.deletionRows.1
      + 156 * t1.deletionRows.1 - 144 * t1.deletionRows.2.1 + 60 * t2.deletionRows.2.1
      - 32 * t3.deletionRows.1 + 112 * t3.deletionRows.2.1 - 183 * t0.deletionRows.2.1
      - 84 * t2.deletionRows.1 - 16 * t4.deletionRows.2.1 + 48 * t3.deletionRows.2.2
      + 39 * b1.totalUpper + 52 * b3.totalUpper + 117 * t0.deletionRows.2.2
      + 60 * t2.deletionRows.2.2 + 32 * t4.deletionRows.2.2
  exact (not_le_of_gt (mul_pos (by positivity) hp)) hc

private theorem exclude31231 {level : ℕ → Level R}
    (h : Rows [.third, .first, .second, .third, .first] level) (hp : 0 < (level 0).scale) : False := by
  have b0 := h.bounds 0 (by decide)
  have b2 := h.bounds 2 (by decide)
  have b3 := h.bounds 3 (by decide)
  have b4 := h.bounds 4 (by decide)
  have b5 := h.bounds 5 (by decide)
  have t0 := h.step 0 .third rfl
  have t1 := h.step 1 .first rfl
  have t2 := h.step 2 .second rfl
  have t3 := h.step 3 .third rfl
  have t4 := h.step 4 .first rfl
  have hc : 5 * (level 0).scale ≤ 0 := by
    linear_combination
      165 * b0.thirdLower + 100 * b2.thirdLower + 80 * b3.thirdLower + 165 * b4.firstLower
      + 11 * b5.thirdLower + 65 * t0.deletionRows.1 + 65 * t0.deletionRows.2.1
      - 100 * t1.deletionRows.2.1 + 85 * t2.deletionRows.1 + 121 * t3.deletionRows.1
      - 44 * t3.deletionRows.2.1 - 11 * t4.deletionRows.2.1 + 65 * t1.deletionRows.1
      - 80 * t2.deletionRows.2.1 - 11 * t4.deletionRows.1 + 100 * t0.deletionRows.2.2
      + 44 * t3.deletionRows.2.2 + 65 * b0.totalUpper + 36 * b3.totalUpper + 11 * b5.totalUpper
      + 20 * t2.deletionRows.2.2 + 33 * t4.deletionRows.2.2
  exact (not_le_of_gt (mul_pos (by positivity) hp)) hc

/-- The local rows of 212 force a violation of the twice-survival inequality
by at least half of the initial scale. -/
private theorem twiceSurvival_margin {level : ℕ → Level R}
    (h : LocalRows [.second, .first, .second] level) :
    (level 0).scale + 10 * (level 1).scale ≤
      2 * ((level 1).total + (level 3).scale) := by
  have b0 := h.bounds 0 (by decide)
  have b1 := h.bounds 1 (by decide)
  have b2 := h.bounds 2 (by decide)
  have b3 := h.bounds 3 (by decide)
  have t0 := h.step 0 .second rfl
  have t1 := h.step 1 .first rfl
  have t2 := h.step 2 .second rfl
  have hc : 7 * ((level 0).scale + 10 * (level 1).scale) ≤
      7 * (2 * ((level 1).total + (level 3).scale)) := by
    linear_combination
      51 * b0.secondLower + 51 * b0.thirdLower + 51 * b1.firstLower + 32 * b2.secondLower
      + 18 * b2.thirdLower + 8 * b3.thirdLower + 19 * t0.deletionRows.1 + 14 * t1.deletionRows.2.1
      - 8 * t2.deletionRows.1 - 32 * t0.deletionRows.2.1 - 18 * t1.deletionRows.1
      - 8 * t2.deletionRows.2.1 + 8 * b3.totalUpper + 19 * t0.deletionRows.2.2
      + 10 * t2.deletionRows.2.2
  exact le_of_mul_le_mul_left hc (by positivity)

private theorem exclude212 {level : ℕ → Level R}
    (h : Rows [.second, .first, .second] level) (hp : 0 < (level 0).scale) : False := by
  have hMargin := twiceSurvival_margin h.toLocalRows
  have hSurvival := h.twiceSurvival 0 rfl rfl rfl
  have hc : (level 0).scale ≤ 0 := by
    linear_combination hMargin + 2 * hSurvival
  exact (not_le_of_gt hp) hc

/-- A block is possible when it admits rows at positive initial scale. -/
private def Possible (word : List Deletion) : Prop :=
  ∃ level : ℕ → Level R, Rows word level ∧ 0 < (level 0).scale

omit [IsStrictOrderedRing R] in
private theorem Possible.block {word : List Deletion}
    (h : Possible (R := R) word) (front back : List Deletion) {part : List Deletion}
    (hw : word = front ++ part ++ back) : Possible (R := R) part := by
  subst word
  obtain ⟨level, rows, hp⟩ := h
  exact ⟨_, rows.restrict, hp.trans_le
    (rows.toLocalRows.initial_le_scale front.length (by simp [List.length_append]))⟩

omit [IsStrictOrderedRing R] in
private theorem Possible.suffix {front word : List Deletion}
    (h : Possible (R := R) (front ++ word)) : Possible (R := R) word :=
  h.block front [] (by rw [List.append_nil])

omit [IsStrictOrderedRing R] in
private theorem Possible.reject {word part : List Deletion}
    (h : Possible (R := R) word)
    (excluded : ∀ {level : ℕ → Level R}, Rows part level → 0 < (level 0).scale → False)
    (front back : List Deletion) (hw : word = front ++ part ++ back) : False := by
  obtain ⟨_, rows, hp⟩ := h.block front back hw
  exact excluded rows hp

variable {a b c d e f g : Deletion} {tail : List Deletion}

private theorem afterTwoFirsts (h : Possible (R := R) (.first :: .first :: a :: tail)) :
    a = .second := by
  cases a
  · exact (h.reject exclude111 [] tail rfl).elim
  · rfl
  · exact (h.reject exclude113 [] tail rfl).elim

private theorem afterSecond (h : Possible (R := R) (.second :: a :: b :: tail)) :
    a = .third ∧ b = .first := by
  cases a with
  | first =>
    exact False.elim (by
      cases b
      · exact h.reject exclude211 [] tail rfl
      · exact h.reject exclude212 [] tail rfl
      · exact h.reject exclude213 [] tail rfl)
  | second =>
    exact False.elim (by
      cases b
      · exact h.reject exclude221 [] tail rfl
      · exact h.reject exclude222 [] tail rfl
      · exact h.reject exclude223 [] tail rfl)
  | third =>
    refine ⟨rfl, ?_⟩
    cases b
    · rfl
    · exact (h.reject exclude232 [] tail rfl).elim
    · exact (h.reject exclude33 [.second] tail rfl).elim

private theorem afterThird (h : Possible (R := R) (.third :: a :: b :: tail)) :
    a = .first := by
  cases a
  · rfl
  · exact False.elim (by
      cases b
      · exact h.reject exclude321 [] tail rfl
      · exact h.reject exclude322 [] tail rfl
      · exact h.reject exclude323 [] tail rfl)
  · exact (h.reject exclude33 [] (b :: tail) rfl).elim

/-- The pair after a second deletion would complete the excluded block 31231. -/
private theorem noAfter312
    (h : Possible (R := R) (.third :: .first :: .second :: a :: b :: tail)) : False := by
  obtain ⟨rfl, rfl⟩ := afterSecond (h.suffix (front := [.third, .first]))
  exact h.reject exclude31231 [] tail rfl

/-- A second deletion can have at most four successors. -/
private theorem secondNearEnd
    (h : Possible (R := R) (.second :: a :: b :: c :: d :: e :: tail)) : False := by
  obtain ⟨rfl, rfl⟩ := afterSecond h
  cases c with
  | first =>
    have hd := afterTwoFirsts (h.suffix (front := [.second, .third]))
    subst d
    exact h.reject exclude23112 [] (e :: tail) rfl
  | second =>
    exact noAfter312 (h.suffix (front := [.second]))
  | third =>
    cases d
    · exact h.reject exclude23131 [] (e :: tail) rfl
    · exact h.reject exclude23132 [] (e :: tail) rfl
    · exact h.reject exclude33 [.second, .third, .first] (e :: tail) rfl

private theorem noLong13
    (h : Possible (R := R) (.first :: .third :: a :: b :: c :: d :: tail)) : False := by
  have ha := afterThird (h.suffix (front := [.first]))
  subst a
  cases b with
  | first =>
    have hc := afterTwoFirsts (h.suffix (front := [.first, .third]))
    subst c
    exact h.reject exclude13112 [] (d :: tail) rfl
  | second =>
    exact noAfter312 (h.suffix (front := [.first]))
  | third =>
    cases c
    · exact h.reject exclude13131 [] (d :: tail) rfl
    · exact h.reject exclude13132 [] (d :: tail) rfl
    · exact h.reject exclude33 [.first, .third, .first] (d :: tail) rfl

/-- A first deletion can have at most six successors. -/
private theorem firstNearEnd
    (h : Possible (R := R) (.first :: a :: b :: c :: d :: e :: f :: g :: tail)) : False := by
  cases a with
  | first =>
    have hb := afterTwoFirsts h
    subst b
    exact secondNearEnd (h.suffix (front := [.first, .first]))
  | second =>
    exact secondNearEnd (h.suffix (front := [.first]))
  | third =>
    exact noLong13 h

end Exclusions

/-- The homogeneous rows cannot hold for nine consecutive transitions
starting at positive scale. -/
theorem nine_impossible {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {word : List Deletion} {level : ℕ → Level R} (hLen : word.length = 9)
    (h : Rows word level) (hPos : 0 < (level 0).scale) : False := by
  have possible : Possible (R := R) word := ⟨level, h, hPos⟩
  match word, hLen with
  | a :: b :: c :: d :: e :: f :: g :: j :: k :: tail, _ =>
    cases a with
    | first => exact firstNearEnd possible
    | second => exact secondNearEnd possible
    | third =>
      have hb := afterThird possible
      subst b
      exact firstNearEnd (possible.suffix (front := [.third]))
  | [], hLen | [_], hLen | [_, _], hLen | [_, _, _], hLen | [_, _, _, _], hLen
  | [_, _, _, _, _], hLen | [_, _, _, _, _, _], hLen | [_, _, _, _, _, _, _], hLen
  | [_, _, _, _, _, _, _, _], hLen => nomatch hLen

end D5.S1.Words.ReturnWords.CassaigneFiveTransitions
