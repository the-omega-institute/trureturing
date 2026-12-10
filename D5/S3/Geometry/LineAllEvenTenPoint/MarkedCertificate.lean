/- GID: D5/S3/Geometry/LineAllEvenTenPoint/MarkedCertificate
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional]
   utility: kind=checker; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.no_spanning_tenPoint_lineAllEven; instance=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/Certificates/Part01.cases0_checked
   digest: Exact determinant row certificates and soundness for ranked real point configurations. -/
import D5.S3.Geometry.LineAllEvenTenPoint.MarkedEightDeterminantRows
import D5.S3.Geometry.LineAllEvenTenPoint.RepeatedSecants

namespace LineAllEven42059.Sweep.RealSweep

inductive EqualityRow where
  | same (event : ℕ) (e f : Edge)
  | middle (event a b probe : ℕ)

structure StrictRow where
  event : ℕ
  earlier : Edge
  later : Edge

structure Certificate where
  equalities : List (ℤ × EqualityRow)
  strict : List (ℤ × StrictRow)

def middleRow (mark a b probe : ℕ) : DeterminantRow :=
  orientedDetTerm mark probe 2 ++ orientedDetTerm a probe (-1) ++
    orientedDetTerm b probe (-1)

def EqualityRow.row (mark : ℕ) : EqualityRow → DeterminantRow
  | .same _ e f => edgeDeterminantRow e f
  | .middle _ a b j => middleRow mark a b j

def StrictRow.row (r : StrictRow) : DeterminantRow :=
  edgeDeterminantRow r.earlier r.later

def middleAt (mark : ℕ) (s : Schedule) (idx a b j : ℕ) : Bool :=
  decide (mark < 8 ∧ a < 8 ∧ b < 8 ∧ j < 8 ∧ mark ≠ a ∧ mark ≠ b ∧ a ≠ b) &&
    s[idx]?.any (fun e =>
      match e.filter (fun l => 1 < l.length) with
      | [l] => l.contains mark && l.contains a && l.contains b &&
          l.all (fun i => i == mark || i == a || i == b)
      | _ => false)

def EqualityRow.valid (mark : ℕ) (s : Schedule) : EqualityRow → Bool
  | .same k e f => edgeAtFor 8 s k e && edgeAtFor 8 s k f
  | .middle k a b j => middleAt mark s k a b j

def StrictRow.valid (s : Schedule) (r : StrictRow) : Bool :=
  edgeAtFor 8 s r.event r.earlier && edgeAtFor 8 s (r.event + 1) r.later

def scaleRow (c : ℤ) (r : DeterminantRow) : DeterminantRow :=
  r.map fun (w, i, j) => (c * w, i, j)

def Certificate.terms (mark : ℕ) (c : Certificate) : DeterminantRow :=
  c.equalities.flatMap (fun (w, r) => scaleRow w (r.row mark)) ++
    c.strict.flatMap (fun (w, r) => scaleRow w r.row)

def addTerm (t : ℤ × ℕ × ℕ) : DeterminantRow → DeterminantRow
  | [] => [t]
  | u :: us =>
    if t.2 == u.2 then (t.1 + u.1, u.2) :: us else u :: addTerm t us

def checkCertificate (mark : ℕ) (s : Schedule) (c : Certificate) : Bool :=
  (c.equalities.all fun p => p.2.valid mark s) &&
    (c.strict.all fun p => decide (0 < p.1) && p.2.valid s) &&
    !c.strict.isEmpty &&
    (((c.terms mark).foldl (fun acc t => addTerm t acc) []).all fun t => t.1 == 0)

noncomputable section

private theorem row_cons (x y : ℕ → ℝ) (t : ℤ × ℕ × ℕ) (r : DeterminantRow) :
    determinantRowValue x y (t :: r) =
      (t.1 : ℝ) * anchoredDet x y t.2.1 t.2.2 + determinantRowValue x y r := by
  obtain ⟨w, i, j⟩ := t
  rfl

private theorem row_append (x y : ℕ → ℝ) (r s : DeterminantRow) :
    determinantRowValue x y (r ++ s) = determinantRowValue x y r + determinantRowValue x y s := by
  simp [determinantRowValue]

private theorem scaleRow_value (x y : ℕ → ℝ) (c : ℤ) (r : DeterminantRow) :
    determinantRowValue x y (scaleRow c r) = c * determinantRowValue x y r := by
  induction r with
  | nil => simp [scaleRow, determinantRowValue]
  | cons t ts ih =>
    obtain ⟨w, i, j⟩ := t
    rw [scaleRow, List.map_cons, row_cons, row_cons, Int.cast_mul]
    change _ + determinantRowValue x y (scaleRow c ts) = _
    rw [ih]
    ring

private theorem addTerm_value (x y : ℕ → ℝ) (t : ℤ × ℕ × ℕ) (r : DeterminantRow) :
    determinantRowValue x y (addTerm t r) =
      determinantRowValue x y (t :: r) := by
  induction r with
  | nil => rfl
  | cons u us ih =>
    simp only [addTerm]
    split
    · rename_i he
      have h := beq_iff_eq.mp he
      simp only [row_cons, Int.cast_add, add_mul, h]
      ac_rfl
    · rw [row_cons, ih, row_cons, row_cons, row_cons]
      ac_rfl

private theorem foldl_addTerm_value (x y : ℕ → ℝ) (terms acc : DeterminantRow) :
    determinantRowValue x y (terms.foldl (fun acc t => addTerm t acc) acc) =
      determinantRowValue x y terms + determinantRowValue x y acc := by
  induction terms generalizing acc with
  | nil => simp [determinantRowValue]
  | cons t ts ih =>
    rw [List.foldl_cons, ih, addTerm_value, row_cons, row_cons]
    ac_rfl

private theorem row_zero (x y : ℕ → ℝ) (r : DeterminantRow)
    (h : ∀ t ∈ r, t.1 = 0) : determinantRowValue x y r = 0 := by
  induction r with
  | nil => rfl
  | cons t ts ih =>
    rw [row_cons, h t (by simp), ih (fun u hu => h u (by simp [hu]))]
    simp

private theorem weighted_rows_value {α : Type} (x y : ℕ → ℝ)
    (row : α → DeterminantRow) (terms : List (ℤ × α)) :
    determinantRowValue x y (terms.flatMap fun (w, r) => scaleRow w (row r)) =
      (terms.map fun (w, r) => (w : ℝ) * determinantRowValue x y (row r)).sum := by
  induction terms with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨w, r⟩ := t
    rw [List.flatMap_cons, List.map_cons, List.sum_cons, row_append, scaleRow_value, ih]

/-- A checked positive combination cannot be realized by any valuation of the
determinant coordinates satisfying the rows' equalities and inequalities. -/
theorem checked_certificate_contradiction {x y : ℕ → ℝ} {mark : ℕ} {s : Schedule}
    {c : Certificate} (h : checkCertificate mark s c = true)
    (hEq : ∀ r : EqualityRow, r.valid mark s = true → determinantRowValue x y (r.row mark) = 0)
    (hLt : ∀ r : StrictRow, r.valid s = true → 0 < determinantRowValue x y r.row) : False := by
  simp only [checkCertificate, Bool.and_eq_true, List.all_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨he, hp⟩, hne⟩, hz⟩ := h
  have hzero := row_zero x y _ hz
  rw [foldl_addTerm_value] at hzero
  change determinantRowValue x y (c.terms mark) + 0 = 0 at hzero
  rw [add_zero, Certificate.terms, row_append, weighted_rows_value, weighted_rows_value] at hzero
  have hEqSum :
      (c.equalities.map fun (w, r) => (w : ℝ) * determinantRowValue x y (r.row mark)).sum = 0 := by
    apply List.sum_eq_zero
    intro v hv
    obtain ⟨⟨w, r⟩, hm, rfl⟩ := List.mem_map.mp hv
    change (w : ℝ) * determinantRowValue x y (r.row mark) = 0
    rw [hEq r (he _ hm), mul_zero]
  have hPos : 0 <
      (c.strict.map fun (w, r) => (w : ℝ) * determinantRowValue x y r.row).sum := by
    apply List.sum_pos
    · intro v hv
      obtain ⟨⟨w, r⟩, hm, rfl⟩ := List.mem_map.mp hv
      exact mul_pos (Int.cast_pos.mpr (hp _ hm).1) (hLt r (hp _ hm).2)
    · simpa using hne
  rw [hEqSum, zero_add] at hzero
  exact (ne_of_gt hPos) hzero

end
end LineAllEven42059.Sweep.RealSweep
