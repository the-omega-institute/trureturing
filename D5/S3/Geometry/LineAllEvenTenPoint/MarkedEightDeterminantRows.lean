/- GID: D5/S3/Geometry/LineAllEvenTenPoint/MarkedEightDeterminantRows
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional]
   utility: kind=none
   digest: Supporting geometry or exact sweep identities for the ten-point exclusion (Marked Eight Determinant Rows). -/
import D5.S3.Geometry.LineAllEvenTenPoint.SixPointDeterminantRows

/-! Determinant constraints for an exact real sweep with any number of labels. -/

namespace LineAllEven42059.Sweep.RealSweep

noncomputable section

private theorem edgeDeterminantRow_value_slope (x y : ℕ → ℝ) (e f : Edge)
    (he : x e.1 < x e.2) (hf : x f.1 < x f.2) :
    determinantRowValue x y (edgeDeterminantRow e f) =
      ((x e.2 - x e.1) * (x f.2 - x f.1)) *
        (slope x y f.1 f.2 - slope x y e.1 e.2) := by
  rw [edgeDeterminantRow_value]
  unfold slope
  field_simp [sub_ne_zero.mpr (ne_of_gt he), sub_ne_zero.mpr (ne_of_gt hf)]

/-- The oriented edge occurs in a single block at the indicated event. -/
def edgeAtFor (n : ℕ) (schedule : Schedule) (index : ℕ) (e : Edge) : Bool :=
  decide (e.1 < e.2) && decide (e.2 < n) &&
    (schedule[index]?).any (fun event =>
      event.any fun block => block.contains e.1 && block.contains e.2)

private theorem edgeAtFor_iff {n : ℕ} {schedule : Schedule} {index : ℕ} {e : Edge} :
    edgeAtFor n schedule index e = true ↔
      (e.1 < e.2 ∧ e.2 < n) ∧
        ∃ event, schedule[index]? = some event ∧
          ∃ block ∈ event, e.1 ∈ block ∧ e.2 ∈ block := by
  cases h : schedule[index]? <;>
    simp [edgeAtFor, h, Bool.and_eq_true, List.any_eq_true]

abbrev IncreasingAbscissaFor (n : ℕ) (x : ℕ → ℝ) : Prop :=
  ∀ i < n, ∀ j < n, i < j → x i < x j

private theorem x_lt_of_edgeAtFor {n : ℕ} {x : ℕ → ℝ} (hx : IncreasingAbscissaFor n x)
    {schedule : Schedule} {index : ℕ} {e : Edge} (h : edgeAtFor n schedule index e = true) :
    x e.1 < x e.2 := by
  obtain ⟨⟨hij, hj⟩, _⟩ := edgeAtFor_iff.mp h
  exact hx e.1 (hij.trans hj) e.2 hj hij

private theorem eventTime_eq_slope_of_edgeAtFor {n : ℕ} {x y : ℕ → ℝ} (hx : IncreasingAbscissaFor n x)
    {schedule : Schedule} (hs : realSchedule (List.range n) x y = schedule)
    {index : ℕ} {e : Edge} (h : edgeAtFor n schedule index e = true) :
    (eventTimes (List.range n) x y)[index]? = some (slope x y e.1 e.2) := by
  obtain ⟨_, event, he, block, hb, hi, hj⟩ := edgeAtFor_iff.mp h
  rw [← hs] at he
  simp only [realSchedule, List.getElem?_map] at he
  cases ht : (eventTimes (List.range n) x y)[index]? with
  | none => simp [ht] at he
  | some t =>
    have htEvent : blocks (List.range n) (score x y t) = event := by
      simpa only [ht, Option.map_some, Option.some.injEq] using he
    rw [← htEvent] at hb
    have hscore := (same_block_iff.mp ⟨block, hb, hi, hj⟩).2.2
    have hslope := (score_eq_iff x y (ne_of_gt (x_lt_of_edgeAtFor hx h))).mp hscore
    rw [hslope]

/-- All edge pairs within an event give equality rows, including pairs
from distinct simultaneous blocks. -/
theorem sweep_same_event_row_eq_zero_for {n : ℕ} {x y : ℕ → ℝ} (hx : IncreasingAbscissaFor n x)
    {schedule : Schedule} (hs : realSchedule (List.range n) x y = schedule)
    {index : ℕ} {e f : Edge} (he : edgeAtFor n schedule index e = true)
    (hf : edgeAtFor n schedule index f = true) :
    determinantRowValue x y (edgeDeterminantRow e f) = 0 := by
  have hSlope := Option.some.inj
    ((eventTime_eq_slope_of_edgeAtFor hx hs hf).symm.trans (eventTime_eq_slope_of_edgeAtFor hx hs he))
  rw [edgeDeterminantRow_value_slope x y e f (x_lt_of_edgeAtFor hx he) (x_lt_of_edgeAtFor hx hf),
    hSlope, sub_self, mul_zero]

/-- An edge from an earlier event and an edge from a later event give a
positive row. The edges point in the increasing abscissa direction. -/
theorem sweep_later_event_row_pos_for {n : ℕ} {x y : ℕ → ℝ} (hx : IncreasingAbscissaFor n x)
    {schedule : Schedule} (hs : realSchedule (List.range n) x y = schedule)
    {index later : ℕ} (horder : index < later)
    {e f : Edge} (he : edgeAtFor n schedule index e = true)
    (hf : edgeAtFor n schedule later f = true) :
    0 < determinantRowValue x y (edgeDeterminantRow e f) := by
  obtain ⟨hi, hti⟩ := List.getElem?_eq_some_iff.mp (eventTime_eq_slope_of_edgeAtFor hx hs he)
  obtain ⟨hj, htj⟩ := List.getElem?_eq_some_iff.mp (eventTime_eq_slope_of_edgeAtFor hx hs hf)
  have hts := List.pairwise_iff_getElem.mp (eventTimes_sorted (List.range n) x y)
    index later hi hj horder
  rw [hti, htj] at hts
  have hxe := x_lt_of_edgeAtFor hx he
  have hxf := x_lt_of_edgeAtFor hx hf
  rw [edgeDeterminantRow_value_slope x y e f hxe hxf]
  exact mul_pos (mul_pos (sub_pos.mpr hxe) (sub_pos.mpr hxf)) (sub_pos.mpr hts)


end
end LineAllEven42059.Sweep.RealSweep

#print axioms LineAllEven42059.Sweep.RealSweep.sweep_same_event_row_eq_zero_for
#print axioms LineAllEven42059.Sweep.RealSweep.sweep_later_event_row_pos_for
