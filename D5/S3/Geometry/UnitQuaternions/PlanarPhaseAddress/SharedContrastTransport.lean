/- GID: D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/SharedContrastTransport
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/SharedContrastTransport
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact nonnegative and positive movement intervals on the three-row, three-column angular cycle. -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators

namespace D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.SharedContrastTransport

noncomputable section

variable {R C : Type} [Fintype R] [Fintype C]

/-- Product fill after subtracting prescribed mass, including a zero remainder. -/
private def residualFill (r : R → ℝ) (c : C → ℝ) (h : ℝ) (i : R) (j : C) : ℝ :=
  r i * c j / h

private theorem apply_zero_of_zero_sum {ι : Type} [Fintype ι]
    (f : ι → ℝ) (nonneg : ∀ i, 0 ≤ f i) (total : (∑ i, f i) = 0) (i : ι) : f i = 0 := by
  apply le_antisymm _ (nonneg i)
  simpa only [total] using
    Finset.single_le_sum (f := f) (fun j _ => nonneg j) (Finset.mem_univ i)

private theorem residual_fill_marginals (r : R → ℝ) (c : C → ℝ) (h : ℝ)
    (r_nonneg : ∀ i, 0 ≤ r i) (c_nonneg : ∀ j, 0 ≤ c j)
    (r_total : (∑ i, r i) = h) (c_total : (∑ j, c j) = h) :
    (∀ i j, 0 ≤ residualFill r c h i j) ∧
    (∀ i, ∑ j, residualFill r c h i j = r i) ∧
    (∀ j, ∑ i, residualFill r c h i j = c j) := by
  have h_nonneg : 0 ≤ h := r_total ▸ Finset.sum_nonneg (fun i _ => r_nonneg i)
  refine ⟨fun i j => div_nonneg (mul_nonneg (r_nonneg i) (c_nonneg j)) h_nonneg, ?_, ?_⟩
  · intro i
    unfold residualFill
    simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← Finset.mul_sum, c_total]
    by_cases hz : h = 0
    · simp [hz, apply_zero_of_zero_sum r r_nonneg (r_total.trans hz) i]
    · exact mul_div_cancel_right₀ _ hz
  · intro j
    unfold residualFill
    simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← Finset.sum_mul, r_total, mul_comm h]
    by_cases hz : h = 0
    · simp [hz, apply_zero_of_zero_sum c c_nonneg (c_total.trans hz) j]
    · exact mul_div_cancel_right₀ _ hz

omit [Fintype R] [Fintype C] in
private theorem residual_fill_pos (r : R → ℝ) (c : C → ℝ) (h : ℝ)
    (r_pos : ∀ i, 0 < r i) (c_pos : ∀ j, 0 < c j) (h_pos : 0 < h) :
    ∀ i j, 0 < residualFill r c h i j :=
  fun i j => div_pos (mul_pos (r_pos i) (c_pos j)) h_pos


abbrev Row := Fin 64
abbrev Column := Fin 4
abbrev Table := Row → Column → ℝ

def positiveCell (i : Row) (j : Column) : Prop :=
  (i = 51 ∧ j = 1) ∨ (i = 55 ∧ j = 2) ∨ (i = 59 ∧ j = 0)

def negativeCell (i : Row) (j : Column) : Prop :=
  (i = 51 ∧ j = 2) ∨ (i = 55 ∧ j = 0) ∨ (i = 59 ∧ j = 1)

private instance (i : Row) (j : Column) : Decidable (positiveCell i j) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

private instance (i : Row) (j : Column) : Decidable (negativeCell i j) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

theorem supports_disjoint (i : Row) (j : Column) : ¬ (positiveCell i j ∧ negativeCell i j) := by
  revert i j
  decide +kernel

def step (A : Table) (t : ℝ) : Table := fun i j =>
  A i j + if positiveCell i j then t else if negativeCell i j then -t else 0

def plusMin (A : Table) : ℝ := min (A 51 1) (min (A 55 2) (A 59 0))
def minusMin (A : Table) : ℝ := min (A 51 2) (min (A 55 0) (A 59 1))

/-- The signs at the six moving cells give both exact endpoint bounds. -/
theorem step_nonneg_iff (A : Table) (A_nonneg : ∀ i j, 0 ≤ A i j) (t : ℝ) :
    (∀ i j, 0 ≤ step A t i j) ↔ -plusMin A ≤ t ∧ t ≤ minusMin A := by
  constructor
  · intro h
    have hp₁ : 0 ≤ A 51 1 + t := h 51 1
    have hp₂ : 0 ≤ A 55 2 + t := h 55 2
    have hp₃ : 0 ≤ A 59 0 + t := h 59 0
    have hm₁ : 0 ≤ A 51 2 + -t := h 51 2
    have hm₂ : 0 ≤ A 55 0 + -t := h 55 0
    have hm₃ : 0 ≤ A 59 1 + -t := h 59 1
    refine ⟨?_, le_min (by linarith) (le_min (by linarith) (by linarith))⟩
    rw [neg_le, plusMin]
    exact le_min (by linarith) (le_min (by linarith) (by linarith))
  · rintro ⟨hp, hm⟩ i j
    have hp' : -t ≤ plusMin A := (neg_le.mp hp)
    have hpos : positiveCell i j → plusMin A ≤ A i j := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)
    have hneg : negativeCell i j → minusMin A ≤ A i j := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)
    unfold step
    split_ifs with plusCell minusCell
    · exact neg_le_iff_add_nonneg.mp (hp'.trans (hpos plusCell))
    · simpa only [sub_eq_add_neg] using sub_nonneg.mpr (hm.trans (hneg minusCell))
    · simpa only [add_zero] using A_nonneg i j


/-- A positive fixed table gives an open interval when the second table is positive. -/
theorem step_pos_iff (A : Table) (A_pos : ∀ i j, 0 < A i j) (t : ℝ) :
    (∀ i j, 0 < step A t i j) ↔ -plusMin A < t ∧ t < minusMin A := by
  constructor
  · intro h
    have hp₁ : 0 < A 51 1 + t := h 51 1
    have hp₂ : 0 < A 55 2 + t := h 55 2
    have hp₃ : 0 < A 59 0 + t := h 59 0
    have hm₁ : 0 < A 51 2 + -t := h 51 2
    have hm₂ : 0 < A 55 0 + -t := h 55 0
    have hm₃ : 0 < A 59 1 + -t := h 59 1
    refine ⟨?_, lt_min (by linarith) (lt_min (by linarith) (by linarith))⟩
    rw [neg_lt, plusMin]
    exact lt_min (by linarith) (lt_min (by linarith) (by linarith))
  · rintro ⟨hp, hm⟩ i j
    have hp' : -t < plusMin A := (neg_lt.mp hp)
    have hpos : positiveCell i j → plusMin A ≤ A i j := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)
    have hneg : negativeCell i j → minusMin A ≤ A i j := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)
    unfold step
    split_ifs with plusCell minusCell
    · have moved := hp'.trans_le (hpos plusCell)
      linarith
    · simpa only [sub_eq_add_neg] using sub_pos.mpr (hm.trans_le (hneg minusCell))
    · simpa only [add_zero] using A_pos i j

private def rowMask (i : Row) : Prop := i = 51 ∨ i = 55 ∨ i = 59
private def colMask (j : Column) : Prop := j = 0 ∨ j = 1 ∨ j = 2
private instance (i : Row) : Decidable (rowMask i) := inferInstanceAs (Decidable (_ ∨ _ ∨ _))
private instance (j : Column) : Decidable (colMask j) := inferInstanceAs (Decidable (_ ∨ _ ∨ _))

private def reserve (positive : Bool) (t : ℝ) : Table := fun i j =>
  if (if positive then positiveCell i j else negativeCell i j) then t else 0

private theorem reserve_apply (polarity : Bool) (t : ℝ) (i : Row) (j : Column) :
    reserve polarity t i j = t * (if (if polarity then positiveCell i j else negativeCell i j) then 1 else 0) := by
  cases polarity <;> simp only [reserve, Bool.false_eq_true, ite_false, ite_true] <;>
    split_ifs <;> simp

private theorem reserve_row (polarity : Bool) (t : ℝ) (i : Row) :
    ∑ j, reserve polarity t i j = if rowMask i then t else 0 := by
  have unitMass : ∑ j : Column, (if (if polarity then positiveCell i j else negativeCell i j) then (1 : ℕ) else 0) =
      if rowMask i then 1 else 0 := by
    revert polarity i
    decide +kernel
  simp only [reserve_apply, ← Finset.mul_sum]
  have value : ∑ j : Column, (if (if polarity then positiveCell i j else negativeCell i j) then (1 : ℝ) else 0) =
      if rowMask i then 1 else 0 := by exact_mod_cast unitMass
  rw [value]
  split_ifs <;> simp

private theorem reserve_column (polarity : Bool) (t : ℝ) (j : Column) :
    ∑ i, reserve polarity t i j = if colMask j then t else 0 := by
  have unitMass : ∑ i : Row, (if (if polarity then positiveCell i j else negativeCell i j) then (1 : ℕ) else 0) =
      if colMask j then 1 else 0 := by
    revert polarity j
    decide +kernel
  simp only [reserve_apply, ← Finset.mul_sum]
  have value : ∑ i : Row, (if (if polarity then positiveCell i j else negativeCell i j) then (1 : ℝ) else 0) =
      if colMask j then 1 else 0 := by exact_mod_cast unitMass
  rw [value]
  split_ifs <;> simp


private def rowResidual (p : Row → ℝ) (t : ℝ) (i : Row) : ℝ :=
  p i - if rowMask i then t else 0
private def colResidual (q : Column → ℝ) (t : ℝ) (j : Column) : ℝ :=
  q j - if colMask j then t else 0

private theorem row_residual_total (p : Row → ℝ) (t : ℝ) (h : ∑ i, p i = 1) :
    ∑ i, rowResidual p t i = 1 - 3*t := by
  have maskSum : ∑ i : Row, (if rowMask i then (1 : ℕ) else 0) = 3 := by decide +kernel
  have maskReal : ∑ i : Row, (if rowMask i then (1 : ℝ) else 0) = 3 := by
    exact_mod_cast maskSum
  simp only [rowResidual, Finset.sum_sub_distrib, h]
  have each (i : Row) : (if rowMask i then t else 0) = t * (if rowMask i then 1 else 0) := by
    split_ifs <;> simp
  simp only [each]
  rw [← Finset.mul_sum, maskReal, mul_comm t]

private theorem col_residual_total (q : Column → ℝ) (t : ℝ) (h : ∑ j, q j = 1) :
    ∑ j, colResidual q t j = 1 - 3*t := by
  have maskSum : ∑ j : Column, (if colMask j then (1 : ℕ) else 0) = 3 := by decide +kernel
  have maskReal : ∑ j : Column, (if colMask j then (1 : ℝ) else 0) = 3 := by
    exact_mod_cast maskSum
  simp only [colResidual, Finset.sum_sub_distrib, h]
  have each (j : Column) : (if colMask j then t else 0) = t * (if colMask j then 1 else 0) := by
    split_ifs <;> simp
  simp only [each]
  rw [← Finset.mul_sum, maskReal, mul_comm t]

private def endpoints (p : Row → ℝ) (q : Column → ℝ) (t : ℝ) (polarity : Bool) : Table :=
  fun i j => reserve polarity t i j + residualFill (rowResidual p t) (colResidual q t) (1-3*t) i j

private theorem endpoint_difference (p : Row → ℝ) (q : Column → ℝ) (t : ℝ) :
    endpoints p q t true = step (endpoints p q t false) t := by
  funext i j
  simp only [endpoints, reserve, step, ite_true, Bool.false_eq_true, ite_false]
  by_cases hp : positiveCell i j
  · have hm : ¬ negativeCell i j := fun hm => supports_disjoint i j ⟨hp, hm⟩
    simp only [ite_eq_left hp, ite_eq_right hm, zero_add, add_comm]
  · by_cases hm : negativeCell i j
    · simp only [ite_eq_right hp, ite_eq_left hm, zero_add]
      linarith
    · simp only [ite_eq_right hp, ite_eq_right hm, add_zero]

def admissible (p : Row → ℝ) (q : Column → ℝ) (A : Table) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ (∀ i, ∑ j, A i j = p i) ∧ (∀ j, ∑ i, A i j = q j)

/-- Both prescribed endpoint tables have the same marginals even at full allocation. -/
private theorem realize_movement (p : Row → ℝ) (q : Column → ℝ) (t : ℝ)
    (nonneg : 0 ≤ t) (p_total : ∑ i, p i = 1) (q_total : ∑ j, q j = 1)
    (p_room : ∀ i, (if rowMask i then t else 0) ≤ p i)
    (q_room : ∀ j, (if colMask j then t else 0) ≤ q j) :
    ∃ A, admissible p q A ∧ admissible p q (step A t) := by
  have fill := residual_fill_marginals (rowResidual p t) (colResidual q t) (1-3*t)
    (fun i => sub_nonneg.mpr (p_room i)) (fun j => sub_nonneg.mpr (q_room j))
    (row_residual_total p t p_total) (col_residual_total q t q_total)
  have both (polarity : Bool) : admissible p q (endpoints p q t polarity) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      apply add_nonneg _ (fill.1 i j)
      unfold reserve
      split_ifs <;> first | exact nonneg | exact le_rfl
    · intro i
      simp only [endpoints, Finset.sum_add_distrib, reserve_row, fill.2.1 i, rowResidual]
      linarith
    · intro j
      simp only [endpoints, Finset.sum_add_distrib, reserve_column, fill.2.2 j, colResidual]
      linarith
  exact ⟨endpoints p q t false, both false, endpoint_difference p q t ▸ both true⟩


/-- The capacity is the smallest mass of the three involved rows and columns. -/
def budget (p : Row → ℝ) (q : Column → ℝ) : ℝ :=
  min (p 51) (min (p 55) (min (p 59) (min (q 0) (min (q 1) (q 2)))))

private theorem budget_iff (p : Row → ℝ) (q : Column → ℝ) (t : ℝ) :
    t ≤ budget p q ↔ (∀ i, rowMask i → t ≤ p i) ∧ (∀ j, colMask j → t ≤ q j) := by
  simp only [budget, le_min_iff]
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
    exact ⟨fun _ h => Or.elim h (fun e => e.symm ▸ h₁) (fun h =>
        Or.elim h (fun e => e.symm ▸ h₂) (fun e => e.symm ▸ h₃)),
      fun _ h => Or.elim h (fun e => e.symm ▸ h₄) (fun h =>
        Or.elim h (fun e => e.symm ▸ h₅) (fun e => e.symm ▸ h₆))⟩
  · rintro ⟨rows, cols⟩
    exact ⟨rows 51 (Or.inl rfl), rows 55 (Or.inr (Or.inl rfl)),
      rows 59 (Or.inr (Or.inr rfl)), cols 0 (Or.inl rfl),
      cols 1 (Or.inr (Or.inl rfl)), cols 2 (Or.inr (Or.inr rfl))⟩

private theorem visited_row (i : Row) (h : rowMask i) : ∃ j, positiveCell i j := by
  rcases h with e | e | e
  · exact ⟨1, Or.inl ⟨e,rfl⟩⟩
  · exact ⟨2, Or.inr (Or.inl ⟨e,rfl⟩)⟩
  · exact ⟨0, Or.inr (Or.inr ⟨e,rfl⟩)⟩

private theorem visited_col (j : Column) (h : colMask j) : ∃ i, positiveCell i j := by
  rcases h with e | e | e
  · exact ⟨59, Or.inr (Or.inr ⟨rfl,e⟩)⟩
  · exact ⟨51, Or.inl ⟨rfl,e⟩⟩
  · exact ⟨55, Or.inr (Or.inl ⟨rfl,e⟩)⟩

/-- A nonnegative signed step is attainable precisely below the marginal budget. -/
theorem movement_attainable (p : Row → ℝ) (q : Column → ℝ) (t : ℝ)
    (nonneg : 0 ≤ t) (p_nonneg : ∀ i, 0 ≤ p i) (q_nonneg : ∀ j, 0 ≤ q j)
    (p_total : ∑ i, p i = 1) (q_total : ∑ j, q j = 1) :
    (∃ A, admissible p q A ∧ admissible p q (step A t)) ↔ t ≤ budget p q := by
  rw [budget_iff]
  constructor
  · rintro ⟨A, start, finish⟩
    have reserved (i : Row) (j : Column) (h : positiveCell i j) : t ≤ step A t i j := by
      simp only [step, ite_eq_left h]
      linarith [start.1 i j]
    refine ⟨?_, ?_⟩
    · intro i hi
      obtain ⟨j, h⟩ := visited_row i hi
      have bound := Finset.single_le_sum (f := step A t i)
        (fun j _ => finish.1 i j) (Finset.mem_univ j)
      exact (reserved i j h).trans (bound.trans_eq (finish.2.1 i))
    · intro j hj
      obtain ⟨i, h⟩ := visited_col j hj
      have bound := Finset.single_le_sum (f := fun i => step A t i j)
        (fun i _ => finish.1 i j) (Finset.mem_univ i)
      exact (reserved i j h).trans (bound.trans_eq (finish.2.2 j))
  · rintro ⟨rows, cols⟩
    refine realize_movement p q t nonneg p_total q_total ?_ ?_
    · intro i
      split_ifs with h
      · exact rows i h
      · exact p_nonneg i
    · intro j
      split_ifs with h
      · exact cols j h
      · exact q_nonneg j


private theorem strict_budget_iff (p : Row → ℝ) (q : Column → ℝ) (t : ℝ) :
    t < budget p q ↔ (∀ i, rowMask i → t < p i) ∧ (∀ j, colMask j → t < q j) := by
  simp only [budget, lt_min_iff]
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
    exact ⟨fun _ h => Or.elim h (fun e => e.symm ▸ h₁) (fun h =>
        Or.elim h (fun e => e.symm ▸ h₂) (fun e => e.symm ▸ h₃)),
      fun _ h => Or.elim h (fun e => e.symm ▸ h₄) (fun h =>
        Or.elim h (fun e => e.symm ▸ h₅) (fun e => e.symm ▸ h₆))⟩
  · rintro ⟨rows, cols⟩
    exact ⟨rows 51 (Or.inl rfl), rows 55 (Or.inr (Or.inl rfl)),
      rows 59 (Or.inr (Or.inr rfl)), cols 0 (Or.inl rfl),
      cols 1 (Or.inr (Or.inl rfl)), cols 2 (Or.inr (Or.inr rfl))⟩

/-- Strict tables realize every smaller step and cannot attain the marginal budget. -/
theorem strict_movement_attainable (p : Row → ℝ) (q : Column → ℝ) (t : ℝ)
    (nonneg : 0 ≤ t) (p_pos : ∀ i, 0 < p i) (q_pos : ∀ j, 0 < q j)
    (p_total : ∑ i, p i = 1) (q_total : ∑ j, q j = 1) :
    (∃ A, admissible p q A ∧ admissible p q (step A t) ∧
      (∀ i j, 0 < A i j) ∧ (∀ i j, 0 < step A t i j)) ↔ t < budget p q := by
  rw [strict_budget_iff]
  constructor
  · rintro ⟨A, _, finish, start_pos, _⟩
    have reserved (i : Row) (j : Column) (h : positiveCell i j) : t < step A t i j := by
      simp only [step, ite_eq_left h]
      linarith [start_pos i j]
    refine ⟨?_, ?_⟩
    · intro i hi
      obtain ⟨j, h⟩ := visited_row i hi
      have bound := Finset.single_le_sum (f := step A t i)
        (fun j _ => finish.1 i j) (Finset.mem_univ j)
      exact (reserved i j h).trans_le (bound.trans_eq (finish.2.1 i))
    · intro j hj
      obtain ⟨i, h⟩ := visited_col j hj
      have bound := Finset.single_le_sum (f := fun i => step A t i j)
        (fun i _ => finish.1 i j) (Finset.mem_univ i)
      exact (reserved i j h).trans_le (bound.trans_eq (finish.2.2 j))
  · rintro ⟨rows, cols⟩
    have rowPos : ∀ i, 0 < rowResidual p t i := by
      intro i
      unfold rowResidual
      split_ifs with h
      · exact sub_pos.mpr (rows i h)
      · simpa only [sub_zero] using p_pos i
    have colPos : ∀ j, 0 < colResidual q t j := by
      intro j
      unfold colResidual
      split_ifs with h
      · exact sub_pos.mpr (cols j h)
      · simpa only [sub_zero] using q_pos j
    have massPos : 0 < 1-3*t := by
      rw [← row_residual_total p t p_total]
      exact Finset.sum_pos (fun i _ => rowPos i) Finset.univ_nonempty
    have fill := residual_fill_marginals (rowResidual p t) (colResidual q t) (1-3*t)
      (fun i => (rowPos i).le) (fun j => (colPos j).le)
      (row_residual_total p t p_total) (col_residual_total q t q_total)
    have pos (polarity : Bool) (i : Row) (j : Column) : 0 < endpoints p q t polarity i j := by
      apply add_pos_of_nonneg_of_pos _ (residual_fill_pos _ _ _ rowPos colPos massPos i j)
      unfold reserve
      split_ifs <;> first | exact nonneg | exact le_rfl
    have both (polarity : Bool) : admissible p q (endpoints p q t polarity) := by
      refine ⟨fun i j => (pos polarity i j).le, ?_, ?_⟩
      · intro i
        simp only [endpoints, Finset.sum_add_distrib, reserve_row, fill.2.1 i, rowResidual]
        linarith
      · intro j
        simp only [endpoints, Finset.sum_add_distrib, reserve_column, fill.2.2 j, colResidual]
        linarith
    have eq := endpoint_difference p q t
    exact ⟨endpoints p q t false, both false, eq ▸ both true, pos false, eq ▸ pos true⟩

end
end D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.SharedContrastTransport
