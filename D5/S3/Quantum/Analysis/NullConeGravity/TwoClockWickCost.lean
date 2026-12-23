/- GID: D5/S3/Quantum/Analysis/NullConeGravity/TwoClockWickCost
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/NullConeGravity/TwoClockWickCost
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Opposite canonical shears have a sharp joint centered Wick variance cost. -/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Analysis.NullConeGravity.TwoClockWickCost

/-- The uncertainty constraint on the centered symmetric pair covariance. -/
def compatible (c x y z : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ c^2 / 4 ≤ x * y - z^2

/-- The centered Wick variance for one calibrated shear of the pair. -/
def shearCost (c k x y z : ℝ) : ℝ :=
  2 * ((x + 2*k*z + k^2*y)^2 + y^2 + 2*(z + k*y)^2) - c^2

/-- Joint cost of the two probes, expressed around their midpoint. -/
def cost (c k x y z : ℝ) : ℝ :=
  shearCost c k x y z + shearCost c (-k) x y z

/-- The diagonal covariance that minimizes the two-probe cost. -/
def optimal (c k x y z : ℝ) : Prop :=
  z = 0 ∧ x = (1 + k^2) * y ∧ x * y = c^2 / 4

private theorem gap_identity (c k x y z : ℝ) :
    cost c k x y z - 4*c^2*k^2 =
      4*(x - (1+k^2)*y)^2 +
      (8*(1+2*k^2))*(x*y - z^2 - c^2/4) +
      (16*(1+2*k^2))*z^2 := by
  unfold cost shearCost
  ring

private theorem cost_lower {c k x y z : ℝ} (h : compatible c x y z) :
    4*c^2*k^2 ≤ cost c k x y z := by
  have hunc : 0 ≤ x*y - z^2 - c^2/4 := sub_nonneg.mpr h.2.2
  have h1 : 0 ≤ 4*(x - (1+k^2)*y)^2 := by positivity
  have h2 : 0 ≤ (8*(1+2*k^2))*(x*y - z^2 - c^2/4) :=
    mul_nonneg (by positivity) hunc
  have h3 : 0 ≤ (16*(1+2*k^2))*z^2 := by positivity
  linarith [gap_identity c k x y z]

private theorem optimal_iff {c k x y z : ℝ} (h : compatible c x y z) :
    cost c k x y z = 4*c^2*k^2 ↔ optimal c k x y z := by
  constructor
  · intro heq
    have hp : 0 < 1 + 2*k^2 := by positivity
    have hunc : 0 ≤ x*y - z^2 - c^2/4 := sub_nonneg.mpr h.2.2
    have h1 : 0 ≤ 4*(x - (1+k^2)*y)^2 := by positivity
    have h2 : 0 ≤ (8*(1+2*k^2))*(x*y - z^2 - c^2/4) :=
      mul_nonneg (by positivity) hunc
    have h3 : 0 ≤ (16*(1+2*k^2))*z^2 := by positivity
    have hgap := gap_identity c k x y z
    rw [heq, sub_self] at hgap
    have hzprod : (16*(1+2*k^2))*z^2 = 0 := by linarith
    have hz2 := (mul_eq_zero.mp hzprod).resolve_left (by positivity : 16*(1+2*k^2) ≠ 0)
    have hz : z = 0 := by simpa using hz2
    have hx2 : (x - (1+k^2)*y)^2 = 0 := by linarith
    have hx : x - (1+k^2)*y = 0 := by simpa using hx2
    have hdetprod : (8*(1+2*k^2))*(x*y - z^2 - c^2/4) = 0 := by linarith
    have hdet := (mul_eq_zero.mp hdetprod).resolve_left (by positivity : 8*(1+2*k^2) ≠ 0)
    refine ⟨hz, sub_eq_zero.mp hx, ?_⟩
    simpa [hz] using sub_eq_zero.mp hdet
  · rintro ⟨rfl, hx, hd⟩
    have hg := gap_identity c k x y 0
    have hdiff : x - (1+k^2)*y = 0 := sub_eq_zero.mpr hx
    simp [hdiff, hd] at hg
    exact sub_eq_zero.mp hg

private theorem attains {c k : ℝ} (hc : 0 < c) :
    ∃ x y z : ℝ, compatible c x y z ∧ cost c k x y z = 4*c^2*k^2 := by
  let s := Real.sqrt (1 + k^2)
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hsq : s^2 = 1 + k^2 := Real.sq_sqrt (by positivity)
  let y := c / (2*s)
  let x := (1 + k^2) * y
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hdet : x * y = c^2 / 4 := by
    dsimp [x, y]
    rw [← hsq]
    field_simp [ne_of_gt hs]
    ring
  have h : compatible c x y 0 := ⟨hx, hy, by simp [hdet]⟩
  exact ⟨x, y, 0, h, (optimal_iff h).2 ⟨rfl, rfl, hdet⟩⟩

/-- The exact finite two-clock Wick cost and its attaining covariance. -/
theorem two_clock_cost :
    let law : ℝ → ℝ → ℝ → ℝ → Prop := compatible
    ∀ (c k : ℝ), 0 < c →
      (∀ (x y z : ℝ), law c x y z →
        4*c^2*k^2 ≤ cost c k x y z ∧
        (cost c k x y z = 4*c^2*k^2 ↔ optimal c k x y z)) ∧
      (∃ x y z : ℝ, law c x y z ∧ cost c k x y z = 4*c^2*k^2) := by
  dsimp only
  intro c k hc
  exact ⟨fun _ _ _ h => ⟨cost_lower h, optimal_iff h⟩, attains hc⟩

end D5.S3.Quantum.Analysis.NullConeGravity.TwoClockWickCost
