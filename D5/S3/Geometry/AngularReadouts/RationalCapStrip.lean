/- GID: D5/S3/Geometry/AngularReadouts/RationalCapStrip
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/RationalCapStrip
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Rational rotations on alternating latitudes produce arbitrarily long strips with the Gram matrix of congruent right isosceles spherical caps. -/
import Mathlib.Tactic

namespace D5.S3.Geometry.AngularReadouts.RationalCapStrip
set_option autoImplicit false

abbrev Point (K : Type*) := K × K × K

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def cosine (t : K) := (1-t^2)/(1+t^2)
def sine (t : K) := 2*t/(1+t^2)

private theorem den (t : K) : 1+t^2 ≠ 0 := by positivity

theorem unit_pair (t : K) : cosine t ^ 2 + sine t ^ 2 = 1 := by
  unfold cosine sine
  field_simp [den]
  ring

def step (t : K) (v : Point K) : Point K :=
  (cosine t*v.1 - sine t*v.2.1, sine t*v.1 + cosine t*v.2.1, -v.2.2)

def vertex (u : K) : ℕ → Point K
  | 0 => (cosine u, 0, sine u)
  | i+1 => step (sine u) (vertex u i)

def dot (v w : Point K) : K := v.1*w.1 + v.2.1*w.2.1 + v.2.2*w.2.2

def det (v w z : Point K) : K :=
  v.1*(w.2.1*z.2.2-w.2.2*z.2.1) - v.2.1*(w.1*z.2.2-w.2.2*z.1) +
  v.2.2*(w.1*z.2.1-w.2.1*z.1)

theorem dot_step (t : K) (v w : Point K) : dot (step t v) (step t w) = dot v w := by
  unfold step dot
  dsimp only
  linear_combination (v.1*w.1 + v.2.1*w.2.1) * unit_pair t

theorem det_step (t : K) (v w z : Point K) :
    det (step t v) (step t w) (step t z) = - det v w z := by
  unfold step det
  dsimp only
  linear_combination (norm := (simp only [det]; ring)) -(det v w z) * unit_pair t

private theorem gram_start (u : K) :
    let v := vertex u 0
    let w := vertex u 1
    let z := vertex u 2
    dot v v = 1 ∧ dot v w = 2*cosine (sine u)-1 ∧
      dot v z = (2*cosine (sine u)-1)^2 := by
  dsimp only
  generalize ht : sine u = t
  have hr := unit_pair u
  rw [ht] at hr
  simp only [vertex, step, dot, ht, mul_zero, add_zero, sub_zero, neg_neg, zero_mul]
  constructor
  · nlinarith [hr]
  constructor
  · rw [show cosine u * (cosine t * cosine u) = cosine u ^ 2 * cosine t by ring]
    rw [show cosine u ^ 2 = 1-t^2 by linarith [hr]]
    unfold cosine
    field_simp [den]
    ring
  · rw [show cosine u * ((cosine t) * (cosine t * cosine u) -
          sine t * (sine t * cosine u)) = (cosine u)^2*((cosine t)^2-(sine t)^2) by ring]
    rw [show (cosine u)^2 = 1-t^2 by linarith [hr]]
    unfold cosine sine
    field_simp [den]
    ring

/-- Consecutive triples are unit vectors with equal leg dot products and the
    square of that value on the remaining edge. This gives orthogonal tangent
    directions at the middle vertex when the leg dot product is in (0,1). -/
theorem gram (u : K) (i : ℕ) :
    dot (vertex u i) (vertex u i) = 1 ∧
    dot (vertex u i) (vertex u (i+1)) = 2*cosine (sine u)-1 ∧
    dot (vertex u i) (vertex u (i+2)) = (2*cosine (sine u)-1)^2 := by
  induction i with
  | zero => exact gram_start u
  | succ i ih => simpa only [vertex, dot_step] using ih

end D5.S3.Geometry.AngularReadouts.RationalCapStrip
