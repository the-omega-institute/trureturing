/- GID: D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/AngularFourthTable
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/AngularFourthTable
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/AngularFourthMoment.actual_fourth_moments; instance=D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/AngularFourthTable.verified_geometry
   digest: Exact held and shuffled fourth moments for the depth-four angular table. -/

import D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.Observability

set_option autoImplicit false

namespace D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.AngularFourthTable

open D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.FiniteReader
open D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.Observability (Row Column lookup)

def address (g : Row) (h : Column) : Address 4 :=
  ⟨g.val * 4 + h.val, by have := g.isLt; have := h.isLt; omega⟩

def held (g : Row) (h : Column) : ℚ := cellArea (address g h)

def rowMass (g : Row) : ℚ := ∑ h : Column, held g h

def columnMass (h : Column) : ℚ := ∑ g : Row, held g h

def shuffled (g : Row) (h : Column) : ℚ := rowMass g * columnMass h

def fourth (p : Phase) : ℚ × ℚ :=
  let (x,y) := phaseCoordinates p
  (x^4 - 6*x^2*y^2 + y^4, 4*x*y*(x^2-y^2))

def fourthReading (law : Row → Column → ℚ) : ℚ × ℚ :=
  (∑ g : Row, ∑ h : Column, law g h * (fourth (lookup g h)).1,
   ∑ g : Row, ∑ h : Column, law g h * (fourth (lookup g h)).2)

private def sumArray {n : ℕ} (f : Fin n → ℚ) : ℚ := (List.ofFn f).sum

private theorem sumArray_eq {n : ℕ} (f : Fin n → ℚ) : sumArray f = ∑ i, f i := by
  induction n with
  | zero => simp [sumArray]
  | succ n ih =>
    unfold sumArray
    rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ]
    congr 1
    exact ih (fun i => f i.succ)

/-- A rational checker for the total mass and two fourth-moment components of an angular table. -/
def check (weights : Row → Column → ℚ) (mass : ℚ) (moment : ℚ × ℚ) : Bool :=
  let sum (f : Row → Column → ℚ) := sumArray (fun g => sumArray (f g))
  decide (sum weights = mass ∧
    sum (fun g h => weights g h * (fourth (lookup g h)).1) = moment.1 ∧
    sum (fun g h => weights g h * (fourth (lookup g h)).2) = moment.2)

theorem check_iff (weights : Row → Column → ℚ) (mass : ℚ) (moment : ℚ × ℚ) :
    check weights mass moment = true ↔
      (∑ g : Row, ∑ h : Column, weights g h) = mass ∧ fourthReading weights = moment := by
  simp only [check, sumArray_eq, decide_eq_true_eq, fourthReading, Prod.ext_iff]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem verified_geometry :
    check held 1 (0,0) = true ∧
      check shuffled 1 (-221140365143/6575631562500,-92140796161/17177160000000) = true := by
  decide +kernel

theorem held_fourth : fourthReading held = (0,0) :=
  ((check_iff held 1 (0,0)).mp verified_geometry.1).2

theorem shuffled_fourth : fourthReading shuffled =
    (-221140365143/6575631562500,-92140796161/17177160000000) :=
  ((check_iff shuffled 1 _).mp verified_geometry.2).2

theorem held_nonnegative (g : Row) (h : Column) : 0 ≤ held g h := by
  unfold held cellArea area
  positivity

theorem shuffled_nonnegative (g : Row) (h : Column) : 0 ≤ shuffled g h := by
  exact mul_nonneg (Finset.sum_nonneg fun j _ => held_nonnegative g j)
    (Finset.sum_nonneg fun j _ => held_nonnegative j h)

theorem held_total : (∑ g : Row, ∑ h : Column, held g h) = 1 :=
  ((check_iff held 1 (0,0)).mp verified_geometry.1).1

/-- Independent draws retain both original angular marginals. -/
theorem same_marginals :
    (∀ g : Row, (∑ h : Column, shuffled g h) = rowMass g) ∧
    (∀ h : Column, (∑ g : Row, shuffled g h) = columnMass h) := by
  have row : (∑ g : Row, rowMass g) = 1 := held_total
  have column : (∑ h : Column, columnMass h) = 1 := by
    unfold columnMass
    rw [Finset.sum_comm, held_total]
  refine ⟨fun g => ?_, fun h => ?_⟩
  · simp only [shuffled, ← Finset.mul_sum, column, mul_one]
  · simp only [shuffled, ← Finset.sum_mul, row, one_mul]

theorem shuffled_total : (∑ g : Row, ∑ h : Column, shuffled g h) = 1 := by
  simpa only [same_marginals.1, rowMass] using held_total

end D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.AngularFourthTable
