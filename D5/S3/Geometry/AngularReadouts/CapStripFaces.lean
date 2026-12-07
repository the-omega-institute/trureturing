/- GID: D5/S3/Geometry/AngularReadouts/CapStripFaces
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/CapStripFaces
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: On an arc shorter than a half turn, the latitude strip has a strictly supporting plane at every consecutive triple. -/
import D5.S3.Geometry.AngularReadouts.RationalCapStrip
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

namespace D5.S3.Geometry.AngularReadouts.CapStripFaces
open RationalCapStrip Real
set_option autoImplicit false

noncomputable def latitude (r t θ : ℝ) (k : ℕ) : Point ℝ :=
  (r*cos (k*θ), r*sin (k*θ), (-1:ℝ)^k*t)

theorem halfangle (t : ℝ) :
    cos (2*arctan t) = cosine t ∧ sin (2*arctan t) = sine t := by
  have hp : 0 < 1+t^2 := by positivity
  have hs := Real.sq_sqrt (le_of_lt hp)
  rw [Real.cos_two_mul, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  unfold cosine sine
  constructor <;> field_simp [ne_of_gt hp, ne_of_gt (Real.sqrt_pos.mpr hp)] <;> nlinarith [congrArg (t * ·) hs]

theorem vertex_latitude (u : ℝ) (i : ℕ) :
    vertex u i = latitude (cosine u) (sine u) (2*arctan (sine u)) i := by
  induction i with
  | zero => simp [vertex,latitude]
  | succ i ih =>
    rw [vertex, ih]
    have h := halfangle (sine u)
    simp only [latitude, step, Nat.cast_add_one, add_mul, one_mul, Real.cos_add, Real.sin_add,
      h.1, h.2, pow_succ, mul_neg, mul_one]
    congr 1
    · ring
    · congr 1 <;> ring

/-- Linear functional at the pivot j, scaled to avoid division by the latitude. -/
noncomputable def plane (r t θ : ℝ) (j : ℕ) (v : Point ℝ) : ℝ :=
  2*t*(cos (j*θ)*v.1+sin (j*θ)*v.2.1) + (-1:ℝ)^j*r*(cos θ-1)*v.2.2

theorem plane_at (r t θ : ℝ) (j k : ℕ) :
    plane r t θ j (latitude r t θ k) =
      r*t*(2*cos ((k:ℝ)*θ-j*θ) + (-1:ℝ)^j*(-1:ℝ)^k*(cos θ-1)) := by
  simp only [plane,latitude, Real.cos_sub]
  ring

private theorem at_distance (r t θ d parity : ℝ) (hr : 0 < r) (ht : 0 < t)
    (hθ : 0 < θ) (hd : d ≤ π) (hp : parity = 1 ∨ parity = -1)
    (h : θ < d) :
    r*t*(2*cos d + parity*(cos θ-1)) < r*t*(1+cos θ) := by
  apply mul_lt_mul_of_pos_left _ (mul_pos hr ht)
  have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi hθ.le hd h
  rcases hp with rfl | rfl <;> linarith [Real.cos_le_one θ]

/-- Every vertex outside the three listed vertices lies strictly below the plane. -/
theorem strict_support (r t θ : ℝ) (hr : 0 < r) (ht : 0 < t) (hθ : 0 < θ)
    (j k : ℕ) (hfar : j+1 < k ∨ k+1 < j) (hspan : |(k:ℝ)*θ-j*θ| ≤ π) :
    plane r t θ j (latitude r t θ k) < r*t*(1+cos θ) := by
  rw [plane_at, ← Real.cos_abs ((k:ℝ)*θ-j*θ)]
  apply at_distance r t θ _ _ hr ht hθ hspan
  · rw [← pow_add]
    exact neg_one_pow_eq_or _ _
  · rcases hfar with h | h
    · have hk : (j:ℝ)+1 < k := by exact_mod_cast h
      exact lt_of_lt_of_le (by nlinarith [mul_lt_mul_of_pos_right hk hθ]) (le_abs_self _)
    · have hk : (k:ℝ)+1 < j := by exact_mod_cast h
      exact lt_of_lt_of_le (by nlinarith [mul_lt_mul_of_pos_right hk hθ]) (neg_le_abs _)

theorem face_plane (r t θ : ℝ) (i : ℕ) :
    let H := plane r t θ (i+1)
    let V := latitude r t θ
    H (V i) = r*t*(1+cos θ) ∧ H (V (i+1)) = r*t*(1+cos θ) ∧
      H (V (i+2)) = r*t*(1+cos θ) := by
  have hs : (-1:ℝ)^i * (-1)^i = 1 := by rw [← mul_pow]; simp
  have h₀ : (i:ℝ)*θ-((i:ℝ)+1)*θ = -θ := by ring
  have h₂ : ((i:ℝ)+2)*θ-((i:ℝ)+1)*θ = θ := by ring
  dsimp only
  simp only [plane_at, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, h₀, h₂, sub_self,
    Real.cos_zero, Real.cos_neg, pow_add]
  constructor
  · linear_combination -(r*t*(cos θ-1))*hs
  constructor
  · linear_combination r*t*(cos θ-1)*hs
  · linear_combination -(r*t*(cos θ-1))*hs

/-- A rational parameter for vertices numbered 0 through N. -/
def parameter (N : ℕ) : ℚ := 1 / (16*((N:ℚ)+1))

theorem parameter_bounds (N : ℕ) :
    let u := ((parameter N : ℚ) : ℝ)
    let t := sine u
    let θ := 2*arctan t
    0 < cosine u ∧ 0 < t ∧ 0 < θ ∧ (N:ℝ)*θ < π ∧
      0 < 2*cosine t-1 ∧ 2*cosine t-1 < 1 := by
  let u := ((parameter N : ℚ) : ℝ)
  have hu : u = 1 / (16*((N:ℝ)+1)) := by simp [u,parameter]
  have hu₀ : 0 < u := by rw [hu]; positivity
  have hu₁ : u ≤ 1/16 := by
    rw [hu, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) N]
  have ht₀ : 0 < sine u := by unfold sine; positivity
  have ht₁ : sine u ≤ 2*u := by
    unfold sine
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (le_of_lt hu₀) (sq_nonneg u)]
  have huN : 16*((N:ℝ)+1)*u = 1 := by rw [hu]; field_simp
  have ha := Real.arctan_le_self ht₀.le
  have htθ : 0 < 2 * arctan (sine u) := by
    exact mul_pos (by norm_num) (Real.arctan_pos.mpr ht₀)
  change 0 < cosine u ∧ 0 < sine u ∧ 0 < 2*arctan (sine u) ∧ _ ∧ _ ∧ _
  refine ⟨?_,ht₀,htθ,?_,?_,?_⟩
  · apply div_pos _ (by positivity)
    nlinarith [sq_nonneg (u-1/16), mul_nonneg (sub_nonneg.mpr hu₁) (show 0 ≤ 1/16+u by positivity)]
  · have h := mul_le_mul_of_nonneg_left (show 2*arctan (sine u) ≤ 4*u by linarith) (Nat.cast_nonneg (α := ℝ) N)
    nlinarith [Real.pi_gt_three]
  · change 0 < 2*((1-(sine u)^2)/(1+(sine u)^2))-1
    rw [sub_pos, ← mul_div_assoc, lt_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (show 0 ≤ 1/8-sine u by linarith) (show 0 ≤ 1/8+sine u by positivity)]
  · unfold cosine
    have h : (1-(sine u)^2)/(1+(sine u)^2) < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith [sq_pos_of_pos ht₀]
    linarith

end D5.S3.Geometry.AngularReadouts.CapStripFaces
