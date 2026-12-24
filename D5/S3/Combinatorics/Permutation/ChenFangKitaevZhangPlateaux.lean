/- GID: D5/S3/Combinatorics/Permutation/ChenFangKitaevZhangPlateaux
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/ChenFangKitaevZhangPlateaux
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Whole-row value transpositions give a mark-preserving bijection of maximal and additive plateau occurrences. -/

import Mathlib.Logic.Equiv.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Order.MinMax

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Permutation.ChenFangKitaevZhangPlateaux

abbrev Row (n : ℕ) := Equiv.Perm (Fin n)
abbrev Mark (n : ℕ) := { i : Fin n // i.val + 1 < n }

def next {n : ℕ} (m : Mark n) : Fin n := ⟨m.val.val + 1, m.property⟩

private theorem mark_ne_next {n : ℕ} (m : Mark n) : m.val ≠ next m := by
  intro h
  have hv := congrArg Fin.val h
  change m.val.val = m.val.val + 1 at hv
  omega

variable {n : ℕ}

def low (ρ : Row n) (i j : Fin n) : Fin n := min (ρ i) (ρ j)

def high (ρ : Row n) (i j : Fin n) : Fin n := max (ρ i) (ρ j)

private theorem row_entries_ne (ρ : Row n) {i j : Fin n} (h : i ≠ j) : ρ i ≠ ρ j :=
  fun e => h (ρ.injective e)

private theorem low_lt_high (ρ : Row n) {i j : Fin n} (h : i ≠ j) :
    low ρ i j < high ρ i j :=
  min_lt_max.mpr (row_entries_ne ρ h)

private def reflect (x y : Fin n) (h : x < y) : Fin n :=
  ⟨x.val + n - y.val, by
    have hx : x.val < y.val := h
    have hy := y.isLt
    omega⟩

private theorem reflect_val (x y : Fin n) (h : x < y) :
    (reflect x y h).val = x.val + n - y.val := rfl

private theorem lt_reflect (x y : Fin n) (h : x < y) : x < reflect x y h := by
  change x.val < x.val + n - y.val
  have hy := y.isLt
  omega

private def reflectedHigh (ρ : Row n) (i j : Fin n) (h : i ≠ j) : Fin n :=
  reflect (low ρ i j) (high ρ i j) (low_lt_high ρ h)

/-- Postcompose the entire row with a value transposition. -/
def swapRow (ρ : Row n) (i j : Fin n) (h : i ≠ j) : Row n :=
  ρ.trans (Equiv.swap (high ρ i j) (reflectedHigh ρ i j h))

private theorem swapRow_of_lt (ρ : Row n) {i j : Fin n} (h : i ≠ j) (hlt : ρ i < ρ j) :
    swapRow ρ i j h i = ρ i ∧ swapRow ρ i j h j = reflect (ρ i) (ρ j) hlt := by
  have href : reflectedHigh ρ i j h = reflect (ρ i) (ρ j) hlt := by
    apply Fin.ext
    simp [reflectedHigh, reflect_val, low, high, min_eq_left hlt.le, max_eq_right hlt.le]
  change Equiv.swap (high ρ i j) (reflectedHigh ρ i j h) (ρ i) = ρ i ∧
    Equiv.swap (high ρ i j) (reflectedHigh ρ i j h) (ρ j) = reflect (ρ i) (ρ j) hlt
  rw [href, high, max_eq_right hlt.le]
  exact ⟨Equiv.swap_apply_of_ne_of_ne hlt.ne (lt_reflect _ _ hlt).ne,
    Equiv.swap_apply_left _ _⟩

private theorem swapRow_of_gt (ρ : Row n) {i j : Fin n} (h : i ≠ j) (hgt : ρ j < ρ i) :
    swapRow ρ i j h i = reflect (ρ j) (ρ i) hgt ∧ swapRow ρ i j h j = ρ j := by
  have href : reflectedHigh ρ i j h = reflect (ρ j) (ρ i) hgt := by
    apply Fin.ext
    simp [reflectedHigh, reflect_val, low, high, min_eq_right hgt.le, max_eq_left hgt.le]
  change Equiv.swap (high ρ i j) (reflectedHigh ρ i j h) (ρ i) = reflect (ρ j) (ρ i) hgt ∧
    Equiv.swap (high ρ i j) (reflectedHigh ρ i j h) (ρ j) = ρ j
  rw [href, high, max_eq_left hgt.le]
  exact ⟨Equiv.swap_apply_left _ _,
    Equiv.swap_apply_of_ne_of_ne hgt.ne (lt_reflect _ _ hgt).ne⟩

private theorem swapRow_orientation (ρ : Row n) {i j : Fin n} (h : i ≠ j) :
    (swapRow ρ i j h i < swapRow ρ i j h j ↔ ρ i < ρ j) ∧
    (swapRow ρ i j h j < swapRow ρ i j h i ↔ ρ j < ρ i) := by
  rcases lt_or_gt_of_ne (row_entries_ne ρ h) with hlt | hgt
  · obtain ⟨hi, hj⟩ := swapRow_of_lt ρ h hlt
    rw [hi, hj]
    have hnew := lt_reflect _ _ hlt
    simp [hlt, hnew, not_lt_of_ge hlt.le, not_lt_of_ge hnew.le]
  · obtain ⟨hi, hj⟩ := swapRow_of_gt ρ h hgt
    rw [hi, hj]
    have hnew := lt_reflect _ _ hgt
    simp [hgt, hnew, not_lt_of_ge hgt.le, not_lt_of_ge hnew.le]

private theorem swapRow_extrema (ρ : Row n) {i j : Fin n} (h : i ≠ j) :
    low (swapRow ρ i j h) i j = low ρ i j ∧
    high (swapRow ρ i j h) i j = reflectedHigh ρ i j h := by
  rcases lt_or_gt_of_ne (row_entries_ne ρ h) with hlt | hgt
  · obtain ⟨hi, hj⟩ := swapRow_of_lt ρ h hlt
    have hnew := lt_reflect _ _ hlt
    constructor
    · simp [low, hi, hj, min_eq_left hlt.le, min_eq_left hnew.le]
    · apply Fin.ext
      simp [high, hi, hj, max_eq_right hnew.le, reflectedHigh, reflect_val,
        low, min_eq_left hlt.le, max_eq_right hlt.le]
  · obtain ⟨hi, hj⟩ := swapRow_of_gt ρ h hgt
    have hnew := lt_reflect _ _ hgt
    constructor
    · simp [low, hi, hj, min_eq_right hgt.le, min_eq_right hnew.le]
    · apply Fin.ext
      simp [high, hi, hj, max_eq_left hnew.le, reflectedHigh, reflect_val,
        low, min_eq_right hgt.le, max_eq_left hgt.le]

private theorem swapRow_gap (ρ : Row n) {i j : Fin n} (h : i ≠ j) :
    (high (swapRow ρ i j h) i j).val - (low (swapRow ρ i j h) i j).val =
      n - (high ρ i j).val := by
  obtain ⟨hlo, hhi⟩ := swapRow_extrema ρ h
  rw [hlo, hhi]
  simp only [reflectedHigh, reflect_val]
  omega

private theorem swapRow_eq_self_iff (ρ : Row n) {i j : Fin n} (h : i ≠ j) :
    swapRow ρ i j h = ρ ↔ (high ρ i j).val + (high ρ i j).val = (low ρ i j).val + n := by
  have ht := (high ρ i j).isLt
  constructor
  · intro heq
    have hh := (swapRow_extrema ρ h).2
    rw [heq] at hh
    have hv := congrArg Fin.val hh
    simp only [reflectedHigh, reflect_val] at hv
    omega
  · intro heq
    have hh : reflectedHigh ρ i j h = high ρ i j := by
      apply Fin.ext
      simp only [reflectedHigh, reflect_val]
      omega
    unfold swapRow
    rw [hh, Equiv.swap_self]
    rfl

/-- The effect of the prescribed value transposition at the two selected columns. -/
structure RowReflectionSpec (ρ : Row n) (i j : Fin n) (τ : Row n) : Prop where
  low_eq : low τ i j = low ρ i j
  high_eq : (high τ i j).val = (low ρ i j).val + n - (high ρ i j).val
  ascending_iff : τ i < τ j ↔ ρ i < ρ j
  descending_iff : τ j < τ i ↔ ρ j < ρ i
  gap_eq : (high τ i j).val - (low τ i j).val = n - (high ρ i j).val
  fixed_iff : τ = ρ ↔ (high ρ i j).val + (high ρ i j).val = (low ρ i j).val + n

/-- The transposition fixes the smaller entry and reflects the larger entry. -/
theorem swapRow_spec (n : ℕ) (i j : Fin n) (h : i ≠ j) (ρ : Row n) :
    RowReflectionSpec ρ i j (swapRow ρ i j h) := by
  obtain ⟨hlo, hhi⟩ := swapRow_extrema ρ h
  obtain ⟨hasc, hdesc⟩ := swapRow_orientation ρ h
  exact ⟨hlo, congrArg Fin.val hhi, hasc, hdesc, swapRow_gap ρ h, swapRow_eq_self_iff ρ h⟩

/-- Reflecting a row twice at the same distinct columns restores the whole row. -/
theorem swapRow_involution (n : ℕ) (i j : Fin n) (h : i ≠ j) (ρ : Row n) :
    swapRow (swapRow ρ i j h) i j h = ρ := by
  have spec := swapRow_spec n i j h ρ
  have hlo := spec.low_eq
  have hhi : high (swapRow ρ i j h) i j = reflectedHigh ρ i j h := Fin.ext spec.high_eq
  have href : reflectedHigh (swapRow ρ i j h) i j h = high ρ i j := by
    apply Fin.ext
    simp only [reflectedHigh, reflect_val]
    rw [hlo, hhi]
    simp only [reflectedHigh, reflect_val]
    have hy := (high ρ i j).isLt
    omega
  apply Equiv.ext
  intro k
  change Equiv.swap (high (swapRow ρ i j h) i j) (reflectedHigh (swapRow ρ i j h) i j h)
      (Equiv.swap (high ρ i j) (reflectedHigh ρ i j h) (ρ k)) = ρ k
  rw [hhi, href, Equiv.swap_comm (reflectedHigh ρ i j h) (high ρ i j)]
  exact Equiv.swap_apply_self _ _ _

private def Opposite (a b c d : ℕ) : Prop :=
  (a < b ∧ d < c) ∨ (b < a ∧ c < d)

private theorem max_plateau_iff {a b c d : ℕ} (hab : a ≠ b) (hcd : c ≠ d) :
    max a c = max b d ↔ Opposite a b c d ∧ max a b = max c d := by
  unfold Opposite
  omega

private theorem sum_plateau_iff {a b c d : ℕ} (hcd : c ≠ d) :
    a + c = b + d ↔ Opposite a b c d ∧ max a b - min a b = max c d - min c d := by
  unfold Opposite
  omega

private theorem low_val (ρ : Row n) (i j : Fin n) :
    (low ρ i j).val = min (ρ i).val (ρ j).val := Fin.val_min _ _

private theorem high_val (ρ : Row n) (i j : Fin n) :
    (high ρ i j).val = max (ρ i).val (ρ j).val := Fin.val_max _ _

def levMax (ρ σ : Row n) (i : Fin n) : ℕ := max (ρ i).val (σ i).val

def levSum (ρ σ : Row n) (i : Fin n) : ℕ := (ρ i).val + (σ i).val

private theorem max_iff_swapped_sum (ρ σ : Row n) {i j : Fin n} (h : i ≠ j) :
    levMax ρ σ i = levMax ρ σ j ↔
      levSum (swapRow ρ i j h) (swapRow σ i j h) i =
        levSum (swapRow ρ i j h) (swapRow σ i j h) j := by
  unfold levMax levSum
  have distinct (τ : Row n) : (τ i).val ≠ (τ j).val :=
    fun he => row_entries_ne τ h (Fin.ext he)
  rw [max_plateau_iff (distinct ρ) (distinct σ),
    sum_plateau_iff (distinct (swapRow σ i j h)),
    ← high_val ρ i j, ← high_val σ i j,
    ← high_val (swapRow ρ i j h) i j, ← high_val (swapRow σ i j h) i j,
    ← low_val (swapRow ρ i j h) i j, ← low_val (swapRow σ i j h) i j,
    (swapRow_spec n i j h ρ).gap_eq, (swapRow_spec n i j h σ).gap_eq]
  have os (τ : Row n) :
      ((swapRow τ i j h i).val < (swapRow τ i j h j).val ↔ (τ i).val < (τ j).val) ∧
      ((swapRow τ i j h j).val < (swapRow τ i j h i).val ↔ (τ j).val < (τ i).val) :=
    ⟨(swapRow_spec n i j h τ).ascending_iff, (swapRow_spec n i j h τ).descending_iff⟩
  unfold Opposite
  rw [(os ρ).1, (os ρ).2, (os σ).1, (os σ).2]
  have hρ := (high ρ i j).isLt
  have hσ := (high σ i j).isLt
  omega

abbrev MarkedRows (n : ℕ) := Mark n × (Row n × Row n)

def MaxPlateau {n : ℕ} (p : MarkedRows n) : Prop :=
  levMax p.2.1 p.2.2 p.1.val = levMax p.2.1 p.2.2 (next p.1)

def SumPlateau {n : ℕ} (p : MarkedRows n) : Prop :=
  levSum p.2.1 p.2.2 p.1.val = levSum p.2.1 p.2.2 (next p.1)

abbrev MaxOccurrence (n : ℕ) := {p : MarkedRows n // MaxPlateau p}
abbrev SumOccurrence (n : ℕ) := {p : MarkedRows n // SumPlateau p}

/-- Reflect both permutation rows at the marked columns while retaining the mark. -/
def swapMarked (p : MarkedRows n) : MarkedRows n :=
  let i := p.1.val
  let j := next p.1
  let h := mark_ne_next p.1
  (p.1, (swapRow p.2.1 i j h, swapRow p.2.2 i j h))

private theorem swapMarked_involution (p : MarkedRows n) : swapMarked (swapMarked p) = p := by
  rcases p with ⟨m, ρ, σ⟩
  simp only [swapMarked, swapRow_involution]

/-- The marked row map transports the maximal plateau predicate to the additive one. -/
theorem result (n : ℕ) (p : MarkedRows n) :
    MaxPlateau p ↔ SumPlateau (swapMarked p) :=
  max_iff_swapped_sum p.2.1 p.2.2 (mark_ne_next p.1)

private theorem sum_iff_max_swapMarked (p : MarkedRows n) :
    SumPlateau p ↔ MaxPlateau (swapMarked p) := by
  simpa only [swapMarked_involution] using (result n (swapMarked p)).symm

/-- An explicit equivalence between the marked occurrences in Problem 5.3. -/
def markedPlateauEquiv (n : ℕ) : MaxOccurrence n ≃ SumOccurrence n where
  toFun p := ⟨swapMarked p.val, (result n p.val).mp p.property⟩
  invFun p := ⟨swapMarked p.val, (sum_iff_max_swapMarked p.val).mp p.property⟩
  left_inv p := Subtype.ext (swapMarked_involution p.val)
  right_inv p := Subtype.ext (swapMarked_involution p.val)

end D5.S3.Combinatorics.Permutation.ChenFangKitaevZhangPlateaux
