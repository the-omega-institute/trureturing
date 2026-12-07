/- GID: D5/S3/Geometry/AngularReadouts/StripNormalReadout
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/StripNormalReadout
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Four successive legs of one parity obey a linear identity that excludes alternating signs under a common directional probe. -/
import D5.S3.Geometry.AngularReadouts.RationalCapStrip

namespace D5.S3.Geometry.AngularReadouts.StripNormalReadout
open RationalCapStrip
set_option autoImplicit false
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def normal (v w : Point K) : Point K :=
  (v.2.1*w.2.2-v.2.2*w.2.1, v.2.2*w.1-v.1*w.2.2, v.1*w.2.1-v.2.1*w.1)

def turn (c s : K) (v : Point K) : Point K :=
  (c*v.1-s*v.2.1, s*v.1+c*v.2.1, v.2.2)

def leg (u : K) (j : ℕ) := normal (vertex u j) (vertex u (j+1))

private theorem normal_step (t : K) (v w : Point K) :
    normal (step t v) (step t w) = turn (-cosine t) (-sine t) (normal v w) := by
  unfold normal step turn
  dsimp only
  congr 1
  · ring
  · congr 1
    · ring
    · linear_combination (v.1*w.2.1-v.2.1*w.1)*unit_pair t

theorem step_two (u : K) (j : ℕ) :
    let c := cosine (sine u)
    let s := sine (sine u)
    leg u (j+2) = turn (c^2-s^2) (2*c*s) (leg u j) := by
  change normal (step _ (step _ _)) (step _ (step _ _)) = _
  rw [normal_step, normal_step]
  unfold leg turn
  dsimp only
  congr 1
  · ring
  · congr 1
    ring

private theorem turn_identity (c s : K) (unit : c^2+s^2=1) (v p : Point K) :
    dot v p + (1+2*c)*dot (turn c s (turn c s v)) p =
      (1+2*c)*dot (turn c s v) p + dot (turn c s (turn c s (turn c s v))) p := by
  unfold turn dot
  dsimp only
  linear_combination ((c-1)*(v.1*p.1+v.2.1*p.2.1) + s*(v.1*p.2.1-v.2.1*p.1))*unit

theorem leg_identity (u : K) (j : ℕ) (p : Point K) :
    let C := cosine (sine u)^2 - sine (sine u)^2
    dot (leg u j) p + (1+2*C)*dot (leg u (j+4)) p =
      (1+2*C)*dot (leg u (j+2)) p + dot (leg u (j+6)) p := by
  have unit := unit_pair (sine u)
  have h : (cosine (sine u)^2 - sine (sine u)^2)^2 +
      (2*cosine (sine u)*sine (sine u))^2 = 1 := by
    linear_combination (cosine (sine u)^2 + sine (sine u)^2 + 1)*unit
  rw [show j+6 = (j+4)+2 by omega, step_two u (j+4),
      show j+4 = (j+2)+2 by omega, step_two u (j+2), step_two u j]
  exact turn_identity _ _ h _ _

theorem no_alternation (u : K) (j : ℕ) (p : Point K)
    (hk : 0 < 1 + 2*(cosine (sine u)^2 - sine (sine u)^2))
    (first : 0 ≤ dot (leg u j) p) (second : dot (leg u (j+2)) p < 0)
    (third : 0 ≤ dot (leg u (j+4)) p) : 0 ≤ dot (leg u (j+6)) p := by
  have eq := leg_identity u j p
  dsimp only at eq
  linarith [mul_nonneg hk.le third, mul_neg_of_pos_of_neg hk second]

end D5.S3.Geometry.AngularReadouts.StripNormalReadout
