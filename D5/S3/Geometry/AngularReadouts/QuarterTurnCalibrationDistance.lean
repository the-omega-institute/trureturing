/- GID: D5/S3/Geometry/AngularReadouts/QuarterTurnCalibrationDistance
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/QuarterTurnCalibrationDistance
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp distance of a pair of squared affine coordinate observations on quarter-turn orbits. -/
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace D5.S3.Geometry.AngularReadouts.QuarterTurnCalibrationDistance

/-- A single squared affine coordinate of the two-address instrument. -/
def reading (a b x : ℝ) : ℝ := (a + b*x)^2/2

/-- Maximum error in the two observed coordinates. -/
def distance (a b x y s t : ℝ) : ℝ :=
  max |reading a b x - reading a b s| |reading a b y - reading a b t|

private theorem observed_component {a b z e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : 1 ≤ |z|) (he : |e| ≤ b^2/2) : a*b - b^2/2 ≤ |a*b*z + e| := by
  have hab := mul_nonneg ha hb
  have hprod : a*b ≤ |a*b*z| := by
    rw [abs_mul, abs_of_nonneg hab]
    simpa using mul_le_mul_of_nonneg_left hz hab
  have triangle := abs_add_le (a*b*z+e) (-e)
  rw [add_neg_cancel_right, abs_neg] at triangle
  linarith

private theorem adjacent {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : x^2 + y^2 = 1) :
    a*b-b^2/2 ≤ distance a b x y (-y) x := by
  let e := b^2/2*(x^2-y^2)
  have he : |e| ≤ b^2/2 := by
    dsimp [e]
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ b^2/2)]
    have bound : |x^2-y^2| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg x],
      by nlinarith [sq_nonneg y]⟩
    simpa using mul_le_mul_of_nonneg_left bound (show 0 ≤ b^2/2 by positivity)
  have left : reading a b x - reading a b (-y) = a*b*(x+y)+e := by
    dsimp [reading,e]; ring
  have right : reading a b y - reading a b x = a*b*(y-x)+(-e) := by
    dsimp [reading,e]; ring
  unfold distance
  rw [left, right]
  by_cases large : 1 ≤ |x+y|
  · exact (observed_component ha hb large he).trans (le_max_left _ _)
  · have small := (sq_lt_one_iff_abs_lt_one (x+y)).2 (lt_of_not_ge large)
    have other : 1 ≤ |y-x| :=
      (one_le_sq_iff_one_le_abs _).1 (by nlinarith)
    exact (observed_component ha hb other (by simpa using he)).trans (le_max_right _ _)

private theorem opposite {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : x^2+y^2=1) :
    a*b-b^2/2 ≤ distance a b x y (-x) (-y) := by
  have comp (z : ℝ) (hz : 1 ≤ |2*z|) :
      a*b-b^2/2 ≤ |reading a b z - reading a b (-z)| := by
    have expand : reading a b z - reading a b (-z) = a*b*(2*z)+0 := by
      dsimp [reading]; ring
    rw [expand]
    apply observed_component ha hb hz
    rw [abs_zero]
    positivity
  by_cases large : 1 ≤ |2*x|
  · exact (comp x large).trans (le_max_left _ _)
  · have small := (sq_lt_one_iff_abs_lt_one (2*x)).2 (lt_of_not_ge large)
    have other : 1 ≤ |2*y| := (one_le_sq_iff_one_le_abs _).1 (by nlinarith)
    exact (comp y other).trans (le_max_right _ _)

/-- For nonnegative amplitudes with b ≤ 2a, the smallest two-coordinate distance for the
three other quarter-turn images over all inputs on the unit circle is a*b-b²/2.
The final equality exhibits two unit directions attaining this value. -/
theorem quarter_turn_minimum (a b : ℝ) (hb : 0 ≤ b) (hba : b ≤ 2*a) :
    (∀ x y : ℝ, x^2+y^2=1 →
      a*b-b^2/2 ≤ distance a b x y (-y) x ∧
      a*b-b^2/2 ≤ distance a b x y (-x) (-y) ∧
      a*b-b^2/2 ≤ distance a b x y y (-x)) ∧
    distance a b (-1) 0 0 (-1) = a*b-b^2/2 := by
  have ha : 0 ≤ a := by linarith
  constructor
  · intro x y h
    have rev := adjacent ha hb (x := y) (y := -x) (by nlinarith)
    simp only [neg_neg] at rev
    have symmetry : distance a b y (-x) x y = distance a b x y y (-x) := by
      unfold distance
      rw [abs_sub_comm (reading a b y) (reading a b x),
          abs_sub_comm (reading a b (-x)) (reading a b y)]
    rw [symmetry] at rev
    exact ⟨adjacent ha hb h,opposite ha hb h,rev⟩
  · have sign : 0 ≤ a*b-b^2/2 := by nlinarith [mul_nonneg hb (sub_nonneg.mpr hba)]
    have delta : reading a b 0-reading a b (-1) = a*b-b^2/2 := by dsimp [reading]; ring
    unfold distance
    rw [abs_sub_comm (reading a b (-1)) (reading a b 0), max_self, delta, abs_of_nonneg sign]

end D5.S3.Geometry.AngularReadouts.QuarterTurnCalibrationDistance
