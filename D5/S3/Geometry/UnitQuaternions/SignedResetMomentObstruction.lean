/- GID: D5/S3/Geometry/UnitQuaternions/SignedResetMomentObstruction
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/SignedResetMomentObstruction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact lower-moment elimination and a sixth-moment obstruction for the signed reset split. -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Exact moment elimination for the equal-short signed reset split. -/

noncomputable section

namespace D5.S3.Geometry.UnitQuaternions.SignedResetMomentObstruction

/-- The pair-minus-triple radial moment, with `second` the second marginal
mismatch rate, `delta` the first marginal minus the pair rate, and `mu`
the total interior triple mass minus the pair mismatch rate. The four radial
slots are the common outer radius, its middle-duration shift, the common
short-split radius, and its middle-duration shift. -/
def moment (a b d second delta mu : ℝ) (k : ℕ) : ℝ :=
  let q := (second + delta - mu) / 2
  let s := a + b + d
  let t := b + d - a
  (mu + q) * s^k - q * (s - 2*b)^k +
    (-mu + second - q) * t^k - (second - q) * (t - 2*b)^k

private theorem moment_two (a b d second delta mu : ℝ) :
    moment a b d second delta mu 2 =
      4 * (a*d*mu + b*d*second + a*b*delta) := by
  unfold moment
  ring

private theorem moment_four (a b d second delta mu : ℝ) :
    moment a b d second delta mu 4 =
      2*(a^2 + 3*b^2 + d^2)*moment a b d second delta mu 2 +
        16*b*(delta*a*(d^2-b^2) + second*d*(a^2-b^2)) := by
  rw [moment_two]
  unfold moment
  ring

private theorem moment_six (a b d second delta mu : ℝ) :
    moment a b d second delta mu 6 =
      (3*a^4 + 30*a^2*b^2 + 10*a^2*d^2 + 15*b^4 +
        30*b^2*d^2 + 3*d^4)*moment a b d second delta mu 2 +
      16*b*(5*a^2 + 3*b^2 + 3*d^2)*
        (delta*a*(d^2-b^2) + second*d*(a^2-b^2)) +
      32*second*b*d*(a^2-b^2)*(d^2-a^2) := by
  rw [moment_two]
  unfold moment
  ring

/-- The two lower even moments uniquely select the two independent controls.
The denominator-cleared form is convenient for exact rational arithmetic. -/
private theorem lower_moment_match_iff (a b d second delta mu : ℝ) (hb : 0 < b) :
    (moment a b d second delta mu 2 = 0 ∧ moment a b d second delta mu 4 = 0) ↔
      (a*d*mu + b*d*second + a*b*delta = 0 ∧
        delta*a*(d^2-b^2) + second*d*(a^2-b^2) = 0) := by
  constructor
  · rintro ⟨h2, h4⟩
    rw [moment_two] at h2
    rw [moment_four, moment_two] at h4
    have h0 : a*d*mu + b*d*second + a*b*delta = 0 := by linarith
    rw [h0] at h4
    constructor
    · exact h0
    · have hb' : 16*b ≠ 0 := by positivity
      have hmul : 16*b*(delta*a*(d^2-b^2) + second*d*(a^2-b^2)) = 0 := by
        simpa using h4
      exact (mul_eq_zero.mp hmul).resolve_left hb'
  · rintro ⟨h2, h4⟩
    constructor
    · rw [moment_two, h2, mul_zero]
    · rw [moment_four, moment_two, h2, h4]
      ring

/-- The exact and unique controls for matching both lower even moments. -/
theorem lower_moments_iff_unique_controls (a b d second delta mu : ℝ)
    (hb : 0 < b) (hba : b < a) (had : a < d) :
    (moment a b d second delta mu 2 = 0 ∧ moment a b d second delta mu 4 = 0) ↔
      (delta = -(second*d*(a^2-b^2))/(a*(d^2-b^2)) ∧
        mu = -(second*b)/a - delta*b/d) := by
  have ha : 0 < a := lt_trans hb hba
  have hd : 0 < d := lt_trans ha had
  have hdb : 0 < d^2-b^2 := by
    have := mul_pos (sub_pos.mpr (lt_trans hba had)) (add_pos hd hb)
    nlinarith
  have hden : a*(d^2-b^2) ≠ 0 := ne_of_gt (mul_pos ha hdb)
  rw [lower_moment_match_iff a b d second delta mu hb]
  constructor
  · rintro ⟨hmu, hdelta⟩
    constructor
    · apply (eq_div_iff hden).2
      nlinarith
    · field_simp [ne_of_gt ha, ne_of_gt hd]
      <;> nlinarith
  · rintro ⟨hdelta, hmu⟩
    constructor
    · rw [hmu]
      field_simp [ne_of_gt ha, ne_of_gt hd] <;> ring
    · have heq := (eq_div_iff hden).mp hdelta
      nlinarith

/-- Even after two independent controls cancel the second and fourth moments,
the sixth moment is a strictly positive exact invariant of the split. -/
theorem sixth_gap_of_equal_lower_moments (a b d second delta mu : ℝ)
    (hb : 0 < b) (hba : b < a) (had : a < d) (hsecond : 0 < second)
    (h2 : moment a b d second delta mu 2 = 0)
    (h4 : moment a b d second delta mu 4 = 0) :
    moment a b d second delta mu 6 =
      32*second*b*d*(a^2-b^2)*(d^2-a^2) ∧
      0 < moment a b d second delta mu 6 := by
  have h := (lower_moment_match_iff a b d second delta mu hb).mp ⟨h2, h4⟩
  have heq : moment a b d second delta mu 6 =
      32*second*b*d*(a^2-b^2)*(d^2-a^2) := by
    rw [moment_six, h2, h.2]
    ring
  refine ⟨heq, ?_⟩
  have ha : 0 < a := lt_trans hb hba
  have hd : 0 < d := lt_trans ha had
  have hab : 0 < a^2-b^2 := by
    have := mul_pos (sub_pos.mpr hba) (add_pos ha hb)
    nlinarith
  have hda : 0 < d^2-a^2 := by
    have := mul_pos (sub_pos.mpr had) (add_pos hd ha)
    nlinarith
  rw [heq]
  positivity

end D5.S3.Geometry.UnitQuaternions.SignedResetMomentObstruction
