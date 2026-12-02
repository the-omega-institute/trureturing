/- GID: D5/S3/Geometry/AngularReadouts/StaggeredPulseCollision
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/StaggeredPulseCollision
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Forgetting the preset labels leaves two exact polynomial tests for collision of the staggered pulse histories. -/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
namespace D5.S3.Geometry.AngularReadouts.StaggeredPulseCollision

/-- The squared outputs at the two opposite presets of a pulse experiment. -/
def scores (m k v : ℝ) : ℝ × ℝ := ((m+k*v)^2, (m-k*v)^2)

def firstHistory (x v : ℝ) : ℝ × ℝ :=
  scores (Real.cos x ^ 2 * Real.cos (3*x)) (Real.sin x * Real.sin (3*x)) v

def secondHistory (x v : ℝ) : ℝ × ℝ :=
  scores (Real.cos x * Real.cos (2*x)^2) (Real.sin (2*x)^2) v

def Coincide (a b : ℝ × ℝ) : Prop :=
  (a.1 = b.1 ∧ a.2 = b.2) ∨ (a.1 = b.2 ∧ a.2 = b.1)

def center (h v : ℝ) : ℝ :=
  h*(h-1)*(8*h^2-7*h+1) + (1-h)^2*(1-8*h)*v^2

def swapFactor (h : ℝ) : ℝ := 32*h^2-32*h+7

def obstruction (h : ℝ) : ℝ := h*(h-1)*(8*h^2-7*h+1)*swapFactor h

/-- The center and the signed half-spreads determine the unordered pair. -/
def CollisionLaw (x v : ℝ) (a : ℝ × ℝ) : Prop :=
  let c := Real.cos x
  let h := c^2
  (Coincide a (secondHistory x v) ↔
    center h v = 0 ∧ v*c*h*(h-1)*swapFactor h = 0) ∧
  (Coincide a (secondHistory x v) → obstruction h = 0)

private theorem coordinates (x v : ℝ) :
    firstHistory x v =
      scores (Real.cos x * Real.cos x^2 * (4*Real.cos x^2-3))
        ((1-Real.cos x^2)*(4*Real.cos x^2-1)) v ∧
    secondHistory x v =
      scores (Real.cos x*(2*Real.cos x^2-1)^2)
        (4*Real.cos x^2*(1-Real.cos x^2)) v := by
  have hs := Real.sin_sq_add_cos_sq x
  constructor
  · unfold firstHistory
    rw [Real.cos_three_mul, Real.sin_three_mul]
    congr 1
    · ring
    · linear_combination (3 - 4*(Real.sin x^2 + (1-Real.cos x^2))) * hs
  · unfold secondHistory
    rw [Real.cos_two_mul, Real.sin_two_mul]
    congr 1
    ring_nf
    linear_combination 4 * Real.cos x^2 * hs

private theorem algebra (c v : ℝ) :
    let h := c^2
    let a := scores (c*h*(4*h-3)) ((1-h)*(4*h-1)) v
    let b := scores (c*(2*h-1)^2) (4*h*(1-h)) v
    Coincide a b ↔ center h v = 0 ∧ v*c*h*(h-1)*swapFactor h = 0 := by
  let h := c^2
  let a := scores (c*h*(4*h-3)) ((1-h)*(4*h-1)) v
  let b := scores (c*(2*h-1)^2) (4*h*(1-h)) v
  let t := v*c*h*(h-1)
  have plus : a.1-b.1 = center h v + 2*t := by unfold a b scores center t h; dsimp; ring
  have minus : a.2-b.2 = center h v - 2*t := by unfold a b scores center t h; dsimp; ring
  have crossPlus : a.1-b.2 = center h v - 2*t*swapFactor h := by
    unfold a b scores center t h swapFactor; dsimp; ring
  have crossMinus : a.2-b.1 = center h v + 2*t*swapFactor h := by
    unfold a b scores center t h swapFactor; dsimp; ring
  change Coincide a b ↔ center h v = 0 ∧ t*swapFactor h = 0
  constructor
  · rintro (⟨p,q⟩ | ⟨p,q⟩)
    · have z : t=0 := by linear_combination (p - q - plus + minus)/4
      exact ⟨by linear_combination (p + q - plus - minus)/2, by rw [z,zero_mul]⟩
    · exact ⟨by linear_combination (p + q - crossPlus - crossMinus)/2,
        by linear_combination (q - p + crossPlus - crossMinus)/4⟩
  · rintro ⟨m,z⟩
    exact Or.inr ⟨by linear_combination crossPlus + m - 2*z,
      by linear_combination crossMinus + m + 2*z⟩

/-- A common middle projection can confuse the two three-segment histories only
at the roots of the obstruction. The two displayed equations decide collision
for each specified value of the middle projection, including zero. -/
theorem pulse_collision (x v : ℝ) : CollisionLaw x v (firstHistory x v) := by
  let c := Real.cos x
  let h := c^2
  change (Coincide _ _ ↔ center h v = 0 ∧ v*c*h*(h-1)*swapFactor h = 0) ∧ _
  have eqv : Coincide (firstHistory x v) (secondHistory x v) ↔
      center h v = 0 ∧ v*c*h*(h-1)*swapFactor h = 0 := by
    rw [(coordinates x v).1,(coordinates x v).2]
    exact algebra c v
  refine ⟨eqv,?_⟩
  intro collision
  obtain ⟨m,z⟩ := eqv.mp collision
  change obstruction h = 0
  rcases mul_eq_zero.mp z with z | z
  · rcases mul_eq_zero.mp z with z | z
    · rcases mul_eq_zero.mp z with z | z
      · rcases mul_eq_zero.mp z with z | z
        · rw [z] at m
          simpa [obstruction,center] using congrArg (fun r => r*swapFactor h) m
        · have hh : h=0 := by simp [h,z]
          simp [obstruction,hh]
      · simp [obstruction,z]
    · simp [obstruction,z]
  · simp [obstruction,z]

end D5.S3.Geometry.AngularReadouts.StaggeredPulseCollision
