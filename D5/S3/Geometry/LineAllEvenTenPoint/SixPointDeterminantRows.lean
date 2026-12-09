/- GID: D5/S3/Geometry/LineAllEvenTenPoint/SixPointDeterminantRows
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional]
   utility: kind=none
   digest: Supporting geometry or exact sweep identities for the ten-point exclusion (Six Point Determinant Rows). -/
import D5.S3.Geometry.LineAllEvenTenPoint.WeightedQuotientSweep

/-! Determinant rows for simultaneous and consecutive events of a real sweep. -/

namespace LineAllEven42059.Sweep.RealSweep

noncomputable section

abbrev Edge := ℕ × ℕ
abbrev DeterminantRow := List (ℤ × ℕ × ℕ)

/-- Anchored determinant in the column indexed by `(i,j)`. -/
def anchoredDet (x y : ℕ → ℝ) (i j : ℕ) : ℝ :=
  (x i - x 0) * (y j - y 0) - (y i - y 0) * (x j - x 0)

def determinantRowValue (x y : ℕ → ℝ) (row : DeterminantRow) : ℝ :=
  (row.map fun (coeff, i, j) => (coeff : ℝ) * anchoredDet x y i j).sum

def orientedDetTerm (i j : ℕ) (coeff : ℤ) : DeterminantRow :=
  if i = 0 ∨ j = 0 ∨ i = j then []
  else if i < j then [(coeff, i, j)] else [(-coeff, j, i)]

/-- Expansion of the incidence wedge for the edges `(a,b)` and `(c,d)`.
Zero columns drop out and reversed indices carry the opposite sign. -/
def edgeDeterminantRow (e f : Edge) : DeterminantRow :=
  orientedDetTerm e.2 f.2 1 ++ orientedDetTerm e.2 f.1 (-1) ++
    orientedDetTerm e.1 f.2 (-1) ++ orientedDetTerm e.1 f.1 1

private theorem determinantRowValue_append (x y : ℕ → ℝ) (r s : DeterminantRow) :
    determinantRowValue x y (r ++ s) = determinantRowValue x y r + determinantRowValue x y s := by
  simp [determinantRowValue]

private theorem orientedDetTerm_value (x y : ℕ → ℝ) (i j : ℕ) (coeff : ℤ) :
    determinantRowValue x y (orientedDetTerm i j coeff) =
      (coeff : ℝ) * anchoredDet x y i j := by
  by_cases hz : i = 0 ∨ j = 0 ∨ i = j
  · rcases hz with h | h | h <;> simp [orientedDetTerm, determinantRowValue,
      anchoredDet, h, mul_comm]
  · by_cases hl : i < j
    · simp [orientedDetTerm, determinantRowValue, hz, hl]
    · simp [orientedDetTerm, determinantRowValue, hz, hl, anchoredDet]
      ring

/-- Evaluation of the integer incidence wedge is the determinant of the
oriented edge vectors. -/
theorem edgeDeterminantRow_value (x y : ℕ → ℝ) (e f : Edge) :
    determinantRowValue x y (edgeDeterminantRow e f) =
      (x e.2 - x e.1) * (y f.2 - y f.1) - (y e.2 - y e.1) * (x f.2 - x f.1) := by
  simp only [edgeDeterminantRow, determinantRowValue_append, orientedDetTerm_value, Int.cast_neg,
    Int.cast_one, anchoredDet]
  ring

private theorem edgeDeterminantRow_value_slope (x y : ℕ → ℝ) (e f : Edge)
    (he : x e.1 < x e.2) (hf : x f.1 < x f.2) :
    determinantRowValue x y (edgeDeterminantRow e f) =
      ((x e.2 - x e.1) * (x f.2 - x f.1)) *
        (slope x y f.1 f.2 - slope x y e.1 e.2) := by
  rw [edgeDeterminantRow_value]
  unfold slope
  field_simp [sub_ne_zero.mpr (ne_of_gt he), sub_ne_zero.mpr (ne_of_gt hf)]

/-- The oriented edge occurs in a single block at the indicated event. -/
def edgeAt (schedule : Schedule) (index : ℕ) (e : Edge) : Bool :=
  decide (e.1 < e.2) && decide (e.2 < 6) &&
    (schedule[index]?).any (fun event =>
      event.any fun block => block.contains e.1 && block.contains e.2)

private theorem edgeAt_iff {schedule : Schedule} {index : ℕ} {e : Edge} :
    edgeAt schedule index e = true ↔
      (e.1 < e.2 ∧ e.2 < 6) ∧
        ∃ event, schedule[index]? = some event ∧
          ∃ block ∈ event, e.1 ∈ block ∧ e.2 ∈ block := by
  cases h : schedule[index]? <;>
    simp [edgeAt, h, Bool.and_eq_true, List.any_eq_true]

abbrev IncreasingAbscissa (x : ℕ → ℝ) : Prop :=
  ∀ i < 6, ∀ j < 6, i < j → x i < x j

private theorem x_lt_of_edgeAt {x : ℕ → ℝ} (hx : IncreasingAbscissa x)
    {schedule : Schedule} {index : ℕ} {e : Edge} (h : edgeAt schedule index e = true) :
    x e.1 < x e.2 := by
  obtain ⟨⟨hij, hj⟩, _⟩ := edgeAt_iff.mp h
  exact hx e.1 (hij.trans hj) e.2 hj hij

private theorem eventTime_eq_slope_of_edgeAt {x y : ℕ → ℝ} (hx : IncreasingAbscissa x)
    {schedule : Schedule} (hs : realSchedule (List.range 6) x y = schedule)
    {index : ℕ} {e : Edge} (h : edgeAt schedule index e = true) :
    (eventTimes (List.range 6) x y)[index]? = some (slope x y e.1 e.2) := by
  obtain ⟨_, event, he, block, hb, hi, hj⟩ := edgeAt_iff.mp h
  rw [← hs] at he
  simp only [realSchedule, List.getElem?_map] at he
  cases ht : (eventTimes (List.range 6) x y)[index]? with
  | none => simp [ht] at he
  | some t =>
    have htEvent : blocks (List.range 6) (score x y t) = event := by
      simpa only [ht, Option.map_some, Option.some.injEq] using he
    rw [← htEvent] at hb
    have hscore := (same_block_iff.mp ⟨block, hb, hi, hj⟩).2.2
    have hslope := (score_eq_iff x y (ne_of_gt (x_lt_of_edgeAt hx h))).mp hscore
    rw [hslope]

/-- All edge pairs within an event give equality rows, including pairs
from distinct simultaneous blocks. -/
theorem sweep_same_event_row_eq_zero {x y : ℕ → ℝ} (hx : IncreasingAbscissa x)
    {schedule : Schedule} (hs : realSchedule (List.range 6) x y = schedule)
    {index : ℕ} {e f : Edge} (he : edgeAt schedule index e = true)
    (hf : edgeAt schedule index f = true) :
    determinantRowValue x y (edgeDeterminantRow e f) = 0 := by
  have hSlope := Option.some.inj
    ((eventTime_eq_slope_of_edgeAt hx hs hf).symm.trans (eventTime_eq_slope_of_edgeAt hx hs he))
  rw [edgeDeterminantRow_value_slope x y e f (x_lt_of_edgeAt hx he) (x_lt_of_edgeAt hx hf),
    hSlope, sub_self, mul_zero]

/-- Any edge from each of two successive events gives a positive row in
earlier-to-later order. Both edges point in the increasing abscissa direction. -/
theorem sweep_next_event_row_pos {x y : ℕ → ℝ} (hx : IncreasingAbscissa x)
    {schedule : Schedule} (hs : realSchedule (List.range 6) x y = schedule)
    {index : ℕ} {e f : Edge} (he : edgeAt schedule index e = true)
    (hf : edgeAt schedule (index + 1) f = true) :
    0 < determinantRowValue x y (edgeDeterminantRow e f) := by
  obtain ⟨hi, hti⟩ := List.getElem?_eq_some_iff.mp (eventTime_eq_slope_of_edgeAt hx hs he)
  obtain ⟨hj, htj⟩ := List.getElem?_eq_some_iff.mp (eventTime_eq_slope_of_edgeAt hx hs hf)
  have hts := List.pairwise_iff_getElem.mp (eventTimes_sorted (List.range 6) x y)
    index (index + 1) hi hj (Nat.lt_succ_self index)
  rw [hti, htj] at hts
  have hxe := x_lt_of_edgeAt hx he
  have hxf := x_lt_of_edgeAt hx hf
  rw [edgeDeterminantRow_value_slope x y e f hxe hxf]
  exact mul_pos (mul_pos (sub_pos.mpr hxe) (sub_pos.mpr hxf)) (sub_pos.mpr hts)

end
end LineAllEven42059.Sweep.RealSweep

#print axioms LineAllEven42059.Sweep.RealSweep.edgeDeterminantRow_value
#print axioms LineAllEven42059.Sweep.RealSweep.sweep_same_event_row_eq_zero
#print axioms LineAllEven42059.Sweep.RealSweep.sweep_next_event_row_pos
