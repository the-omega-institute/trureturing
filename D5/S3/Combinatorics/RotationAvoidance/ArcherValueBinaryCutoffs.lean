/- GID: D5/S3/Combinatorics/RotationAvoidance/ArcherValueBinaryCutoffs
   generality: G
   mirror-B: D5/B/S3/Combinatorics/RotationAvoidance/ArcherValueBinaryCutoffs
   mirror-E: none(waiver:value-binary-cutoffs)
   anchors: [D5/S3/Combinatorics/RotationAvoidance/ArcherBinarySideEncoding,
     D5/S3/Combinatorics/RotationAvoidance/ArcherValueCutoffs]
   utility: none
   digest: Binary value-side cutoffs for the Archer cyclic 1432 decoder. -/

import D5.S3.Combinatorics.RotationAvoidance.ArcherBinarySideEncoding
import D5.S3.Combinatorics.RotationAvoidance.ArcherValueCutoffs

/-! The value decoder reads interval membership from the bits in position order. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ArcherCyclic1432

variable {m : ℕ}

/-- An ordinary adjacent pair of zeros preceded by a one. -/
def ValueLongLow (color : Fin (m + 1) → Bool) : Prop :=
  ∃ p b : Fin (m + 1), p < b ∧ color p = true ∧ b ≠ Fin.last m ∧
    color b = false ∧ color (finRotate (m + 1) b) = false

/-- An ordinary adjacent pair of ones followed by a zero and then a one. -/
def ValueLongHigh (color : Fin (m + 1) → Bool) : Prop :=
  ∃ b p q : Fin (m + 1), b < p ∧ p < q ∧ color p = false ∧ color q = true ∧
    b ≠ Fin.last m ∧ color b = true ∧ color (finRotate (m + 1) b) = true

private theorem valueCut_of_pOrder_symm {color : Fin (m + 1) → Bool}
    {w : Equiv.Perm (Fin (m + 1))} (h : POrder color w.symm) :
    ∃ cut : ℕ, StrictMonoOn w {i | (w i).val < cut} ∧
      StrictMonoOn w {i | cut ≤ (w i).val} ∧
      (∀ i, valueIntervalSide w cut i = 0 ↔ color i = false) ∧
      (∀ i, valueIntervalSide w cut i = 1 ↔ color i = true) := by
  obtain ⟨cut, _, hleft, hright, hcolor⟩ := pOrder_iff_cut.mp h
  have hsides (i : Fin (m + 1)) :
      (valueIntervalSide w cut i = 0 ↔ color i = false) ∧
      (valueIntervalSide w cut i = 1 ↔ color i = true) := by
    have hbit : color i = !(decide ((w i).val < cut)) := by
      simpa only [positionColor, Equiv.symm_symm] using congrFun hcolor i
    by_cases hi : (w i).val < cut <;> simp [valueIntervalSide, hbit, hi]
  refine ⟨cut, ?_, ?_, fun i => (hsides i).1, fun i => (hsides i).2⟩
  · intro i hi j hj hij
    exact (hleft.lt_iff_lt (a := w i) (b := w j) hi hj).mp (by
      simpa only [Equiv.symm_apply_apply] using hij)
  · intro i hi j hj hij
    exact (hright.lt_iff_lt (a := w i) (b := w j) hi hj).mp (by
      simpa only [Equiv.symm_apply_apply] using hij)

private theorem valueRun_iffs {color : Fin (m + 1) → Bool}
    {w : Equiv.Perm (Fin (m + 1))} {cut : ℕ}
    (hside0 : ∀ i, valueIntervalSide w cut i = 0 ↔ color i = false)
    (hside1 : ∀ i, valueIntervalSide w cut i = 1 ↔ color i = true) :
    (HasNoninitialLongLowRun w cut ↔ ValueLongLow color) ∧
      (HasNonfinalLongHighRun w cut ↔ ValueLongHigh color) := by
  constructor
  · simp only [HasNoninitialLongLowRun, OrdinaryValueIntervalEdge, ValueLongLow, hside0, hside1]
  · simp only [HasNonfinalLongHighRun, OrdinaryValueIntervalEdge, ValueLongHigh, hside0, hside1]

private theorem exists_adjacent_valueDescent {color : Fin (m + 1) → Bool}
    (hcross : Crosses color) :
    ∃ b : Fin (m + 1), b ≠ Fin.last m ∧ color b = true ∧
      color (finRotate (m + 1) b) = false := by
  classical
  obtain ⟨x, y, hxy, hx, hy⟩ := hcross
  -- The first zero after x has a one immediately to its left.
  let P (i : Fin (m + 1)) := x < i ∧ color i = false
  have hP : ∃ i, P i := ⟨y, hxy, hy⟩
  let u := Fin.find P hP
  have hu : P u := Fin.find_spec hP
  have hxu := Fin.lt_def.mp hu.1
  let b : Fin (m + 1) := ⟨u.val - 1, (Nat.sub_le _ _).trans_lt u.isLt⟩
  have hbu : b.val + 1 = u.val := by
    change u.val - 1 + 1 = u.val
    omega
  have hb : b ≠ Fin.last m := by
    intro he
    have hbval : b.val = m := by rw [he, Fin.val_last]
    have hubound := u.isLt
    omega
  have hrot : finRotate (m + 1) b = u := Fin.ext ((coe_finRotate_of_ne_last hb).trans hbu)
  have hxb : x ≤ b := Fin.le_def.mpr (by omega)
  have hbit : color b = true := by
    by_cases he : x = b
    · simpa only [← he] using hx
    · apply Bool.eq_true_of_ne_false
      intro hfalse
      have hbu' : b < u := Fin.lt_def.mpr (by omega)
      exact Fin.find_min hP hbu' (show P b from ⟨hxb.lt_of_ne he, hfalse⟩)
  exact ⟨b, hb, hbit, by simpa only [hrot] using hu.2⟩

/-- A decoded crossing word avoids decreasing triples when both run obstructions are
absent and its last bit is zero. -/
theorem avoidsDecreasing_three_valueSideEquiv_iff
    (b : {color : Fin (m + 1) → Bool // color 0 = false ∧ Crosses color}) :
    AvoidsDecreasing (successorOfWord ((valueSideEquiv m) b).val) 3 ↔
      ¬ ValueLongLow b.val ∧ ¬ ValueLongHigh b.val ∧ b.val (Fin.last m) = false := by
  have hroot := ((valueSideEquiv m) b).prop.1
  obtain ⟨cut, hlow, hhigh, hside0, hside1⟩ :=
    valueCut_of_pOrder_symm (pOrder_symm_valueSideEquiv m b)
  obtain ⟨hlowRun, hhighRun⟩ := valueRun_iffs hside0 hside1
  have hedge : ∃ i, OrdinaryValueIntervalEdge ((valueSideEquiv m) b).val cut i 1 0 := by
    obtain ⟨i, hi, hsrc, hdst⟩ := exists_adjacent_valueDescent b.prop.2
    exact ⟨i, hi, (hside1 i).mpr hsrc, (hside0 (finRotate (m + 1) i)).mpr hdst⟩
  simpa only [hlowRun, hhighRun, hside1, hedge, and_true, not_or, Bool.not_eq_true] using
    avoidsDecreasing_three_valueInterval_iff hlow hhigh hroot

/-- A decoded crossing word contains a decreasing quadruple exactly when its last bit is
one and it has one of the two run obstructions. -/
theorem avoidsDecreasing_four_valueSideEquiv_iff
    (b : {color : Fin (m + 1) → Bool // color 0 = false ∧ Crosses color}) :
    AvoidsDecreasing (successorOfWord ((valueSideEquiv m) b).val) 4 ↔
      ¬ (b.val (Fin.last m) = true ∧ (ValueLongLow b.val ∨ ValueLongHigh b.val)) := by
  have hroot := ((valueSideEquiv m) b).prop.1
  obtain ⟨_, hlow, hhigh, hside0, hside1⟩ :=
    valueCut_of_pOrder_symm (pOrder_symm_valueSideEquiv m b)
  obtain ⟨hlowRun, hhighRun⟩ := valueRun_iffs hside0 hside1
  simpa only [hlowRun, hhighRun, hside1] using
    avoidsDecreasing_four_valueInterval_iff hlow hhigh hroot

end ArcherCyclic1432
