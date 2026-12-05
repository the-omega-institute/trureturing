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

private theorem exclude1121 {level : ℕ → Level R}
    (h : Rows [.first, .first, .second, .first] level) (hp : 0 < (level 0).scale) : False := by
  have b0 := h.bounds 0 (by decide)
  have b1 := h.bounds 1 (by decide)
  have b2 := h.bounds 2 (by decide)
  have b4 := h.bounds 4 (by decide)
  have t0 := h.step 0 .first rfl
  have t1 := h.step 1 .first rfl
  have t2 := h.step 2 .second rfl
  have t3 := h.step 3 .first rfl
  have hc : 5 * (level 0).scale ≤ 0 := by
    linear_combination
      40 * b0.firstLower + 40 * b0.secondLower + 40 * b1.secondLower + 25 * b2.secondLower
      + 14 * b2.thirdLower + 2 * b4.firstUpper + 2 * b4.secondLower + 15 * t0.deletionRows.2.1
      + 11 * t1.deletionRows.2.1 - 4 * t2.deletionRows.1 + 2 * t3.deletionRows.2.1
      - 25 * t0.deletionRows.1 - 14 * t1.deletionRows.1 - 4 * t2.deletionRows.2.1
      - 2 * t3.deletionRows.1 + 15 * t0.deletionRows.2.2 + 11 * t1.deletionRows.2.2
      + 10 * t2.deletionRows.2.2 + 2 * t3.deletionRows.2.2
  exact (not_le_of_gt (mul_pos (by positivity) hp)) hc

private theorem exclude1122 {level : ℕ → Level R}
    (h : Rows [.first, .first, .second, .second] level) (hp : 0 < (level 0).scale) : False := by
  have b0 := h.bounds 0 (by decide)
  have b1 := h.bounds 1 (by decide)
  have b2 := h.bounds 2 (by decide)
  have b3 := h.bounds 3 (by decide)
  have b4 := h.bounds 4 (by decide)
  have t0 := h.step 0 .first rfl
  have t1 := h.step 1 .first rfl
  have t2 := h.step 2 .second rfl
  have t3 := h.step 3 .second rfl
  have hc : 3 * (level 0).scale ≤ 0 := by
    linear_combination
      54 * b0.firstLower + 54 * b0.secondLower + 54 * b1.secondLower + 35 * b2.secondLower
      + 20 * b2.thirdLower + 6 * b3.thirdLower + 2 * b4.secondUpper + 21 * t0.deletionRows.2.1
      + 15 * t1.deletionRows.2.1 - 4 * t2.deletionRows.1 - 33 * t0.deletionRows.1
      - 18 * t1.deletionRows.1 - 6 * t2.deletionRows.2.1 - 2 * t3.deletionRows.2.1
      + 21 * t0.deletionRows.2.2 + 15 * t1.deletionRows.2.2 + 14 * t2.deletionRows.2.2
      + 4 * t3.deletionRows.2.2
  exact (not_le_of_gt (mul_pos (by positivity) hp)) hc

private theorem exclude3122 {level : ℕ → Level R}
    (h : Rows [.third, .first, .second, .second] level) (hp : 0 < (level 0).scale) : False := by
  have b0 := h.bounds 0 (by decide)
  have b2 := h.bounds 2 (by decide)
  have b3 := h.bounds 3 (by decide)
  have b4 := h.bounds 4 (by decide)
  have t0 := h.step 0 .third rfl
  have t1 := h.step 1 .first rfl
  have t2 := h.step 2 .second rfl
  have t3 := h.step 3 .second rfl
  have hc : 1 * (level 0).scale ≤ 0 := by
    linear_combination
      8 * b0.thirdLower + 5 * b2.thirdLower + 4 * b3.thirdLower + 5 * b4.firstLower
      + 3 * b4.secondUpper + 3 * t0.deletionRows.1 + 3 * t0.deletionRows.2.1
      - 5 * t1.deletionRows.2.1 + 4 * t2.deletionRows.1 + 5 * t3.deletionRows.1
      + 3 * t1.deletionRows.1 - 4 * t2.deletionRows.2.1 - 3 * t3.deletionRows.2.1
      + 5 * t0.deletionRows.2.2 + 3 * b0.totalUpper + t2.deletionRows.2.2 + t3.deletionRows.2.2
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

/-- Contiguous transition lists excluded by the gap rows. -/
private def forbidden : List (List Deletion) :=
  [[.third, .third],
   [.first, .first, .first],
   [.first, .first, .third],
   [.second, .first, .first],
   [.second, .first, .second],
   [.second, .first, .third],
   [.second, .second, .first],
   [.second, .second, .second],
   [.second, .second, .third],
   [.second, .third, .second],
   [.third, .second, .first],
   [.third, .second, .second],
   [.third, .second, .third],
   [.first, .first, .second, .first],
   [.first, .first, .second, .second],
   [.third, .first, .second, .second],
   [.first, .third, .first, .first, .second],
   [.first, .third, .first, .third, .first],
   [.first, .third, .first, .third, .second],
   [.second, .third, .first, .first, .second],
   [.second, .third, .first, .third, .first],
   [.second, .third, .first, .third, .second],
   [.third, .first, .second, .third, .first]]

/-- Every listed transition pattern is impossible at positive scale. -/
private theorem forbidden_impossible {word : List Deletion} {level : ℕ → Level R}
    (hw : word ∈ forbidden) (h : Rows word level) (hp : 0 < (level 0).scale) : False := by
  simp only [forbidden, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exclude33 h hp
  · exact exclude111 h hp
  · exact exclude113 h hp
  · exact exclude211 h hp
  · exact exclude212 h hp
  · exact exclude213 h hp
  · exact exclude221 h hp
  · exact exclude222 h hp
  · exact exclude223 h hp
  · exact exclude232 h hp
  · exact exclude321 h hp
  · exact exclude322 h hp
  · exact exclude323 h hp
  · exact exclude1121 h hp
  · exact exclude1122 h hp
  · exact exclude3122 h hp
  · exact exclude13112 h hp
  · exact exclude13131 h hp
  · exact exclude13132 h hp
  · exact exclude23112 h hp
  · exact exclude23131 h hp
  · exact exclude23132 h hp
  · exact exclude31231 h hp

end Exclusions

private def avoids (word : List Deletion) : Bool :=
  !(forbidden.any fun bad => decide (bad <:+: word))

private theorem avoids_spec {word : List Deletion} :
    avoids word = true ↔ ∀ bad ∈ forbidden, ¬ bad <:+: word := by
  simp [avoids]

private def appendDigit (word : List Deletion) : List (List Deletion) :=
  [word ++ [.first], word ++ [.second], word ++ [.third]]

private def avoidingPrefixes : ℕ → List (List Deletion)
  | 0 => [[]]
  | n + 1 => ((avoidingPrefixes n).flatMap appendDigit).filter avoids

private theorem mem_avoidingPrefixes (word : List Deletion) (n : ℕ) :
    word ∈ avoidingPrefixes n ↔ word.length = n ∧ avoids word = true := by
  induction n generalizing word with
  | zero =>
    simp [avoidingPrefixes]
    rintro rfl
    decide
  | succ n ih =>
    simp only [avoidingPrefixes, List.mem_filter, List.mem_flatMap]
    constructor
    · rintro ⟨⟨pre, hpre, hw⟩, hAvoid⟩
      have hlen := ((ih pre).mp hpre).1
      simp only [appendDigit, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;>
        simp [hlen, hAvoid]
    · rintro ⟨hlen, hAvoid⟩
      rcases List.eq_nil_or_concat word with rfl | ⟨pre, d, rfl⟩
      · simp at hlen
      have hpLen : pre.length = n := by simpa [List.concat_eq_append] using hlen
      have hpAvoid : avoids pre = true := avoids_spec.mpr (fun bad hb hi =>
        avoids_spec.mp hAvoid bad hb (hi.trans (by
          rw [List.concat_eq_append]
          exact (List.prefix_append pre [d]).isInfix)))
      refine ⟨⟨pre, (ih pre).mpr ⟨hpLen, hpAvoid⟩, ?_⟩, hAvoid⟩
      cases d <;> simp [appendDigit, List.concat_eq_append]

private theorem avoidingPrefixes_eight :
    avoidingPrefixes 8 =
      [[.third, .first, .first, .second, .third, .first, .second, .first],
       [.third, .first, .first, .second, .third, .first, .second, .third]] := by decide

private theorem avoidingPrefixes_nine : avoidingPrefixes 9 = [] := by
  rw [avoidingPrefixes, avoidingPrefixes_eight]
  decide

/-- Every nine-transition list contains a forbidden contiguous pattern. -/
private theorem nine_contains_forbidden {word : List Deletion} (h : word.length = 9) :
    ∃ bad ∈ forbidden, bad <:+: word := by
  by_contra! hAvoid
  have hMem := (mem_avoidingPrefixes word 9).mpr ⟨h, avoids_spec.mpr hAvoid⟩
  simp only [avoidingPrefixes_nine, List.not_mem_nil] at hMem

/-- The homogeneous rows cannot hold for nine consecutive transitions
starting at positive scale. -/
theorem nine_impossible {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {word : List Deletion} {level : ℕ → Level R} (hLen : word.length = 9)
    (h : Rows word level) (hPos : 0 < (level 0).scale) : False := by
  obtain ⟨bad, hb, front, back, rfl⟩ := nine_contains_forbidden hLen
  have hp := h.toLocalRows.initial_le_scale front.length (by simp [List.length_append])
  exact forbidden_impossible hb h.restrict (hPos.trans_le hp)

end D5.S1.Words.ReturnWords.CassaigneFiveTransitions
