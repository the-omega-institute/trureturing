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
private def Pointwise (x v : ℝ) (a : ℝ × ℝ) : Prop :=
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
private theorem pointwise (x v : ℝ) : Pointwise x v (firstHistory x v) := by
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

private theorem physical_phase (x : ℝ) :
    obstruction ((Real.cos x)^2) = 0 ↔
      ∃ v : ℝ, 0 ≤ v ∧ v ≤ 1 ∧ Coincide (firstHistory x v) (secondHistory x v) := by
  let h := (Real.cos x)^2
  change obstruction h = 0 ↔ _
  constructor
  · intro hp
    change h * (h-1) * (8*h^2-7*h+1) * swapFactor h = 0 at hp
    rcases mul_eq_zero.mp hp with hbase | hq
    · refine ⟨0, by norm_num, by norm_num, (pointwise x 0).1.mpr ?_⟩
      exact ⟨by simpa [center, h] using hbase, by simp⟩
    · let w : ℝ := (21-26*h)/98
      have hh : 0 ≤ h := sq_nonneg _
      have hq' : 32*h^2-32*h+7 = 0 := hq
      have hlt : h < 3/4 := by
        by_contra! hle
        have hm := mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ h-1/4 by linarith)
        nlinarith
      have hw : 0 ≤ w := by dsimp [w]; linarith
      have hw1 : w ≤ 1 := by dsimp [w]; linarith
      refine ⟨Real.sqrt w, Real.sqrt_nonneg _, ?_, (pointwise x (Real.sqrt w)).1.mpr ?_⟩
      · have hs := Real.sq_sqrt hw
        have hsn := Real.sqrt_nonneg w
        by_contra! hgt
        have hm := mul_pos (show 0 < Real.sqrt w - 1 by linarith)
          (show 0 < Real.sqrt w + 1 by linarith)
        nlinarith
      · change center h (Real.sqrt w) = 0 ∧
          Real.sqrt w * Real.cos x * h * (h-1) * swapFactor h = 0
        refine ⟨?_, by simp [hq]⟩
        unfold center
        rw [Real.sq_sqrt hw]
        dsimp [w]
        linear_combination ((h-1)*(31*h-3)/98) * hq'
  · rintro ⟨v, _, _, hv⟩
    exact (pointwise x v).2 hv

/-- A prescribed middle projection has an exact algebraic test. A phase allows
some admissible middle projection exactly when the obstruction vanishes. -/
def CollisionLaw (x v : ℝ) (a : ℝ × ℝ) : Prop :=
  let c := Real.cos x
  let h := c^2
  (Coincide a (secondHistory x v) ↔
    center h v = 0 ∧ v*c*h*(h-1)*swapFactor h = 0) ∧
  (obstruction h = 0 ↔
    ∃ w : ℝ, 0 ≤ w ∧ w ≤ 1 ∧ Coincide (firstHistory x w) (secondHistory x w))

/-- The phase obstruction exactly classifies the possible physical collisions.
For a fixed phase and middle projection, the two equations decide coincidence. -/
theorem pulse_collision (x v : ℝ) : CollisionLaw x v (firstHistory x v) :=
  ⟨(pointwise x v).1, physical_phase x⟩

end D5.S3.Geometry.AngularReadouts.StaggeredPulseCollision
