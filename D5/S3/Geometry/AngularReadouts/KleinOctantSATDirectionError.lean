/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATDirectionError
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATDirectionError
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Relative perturbations of two nonzero raw direction vectors control the squared cosine of their angle before a port contraction. The estimate is independent of dimension and covers normalized real coordinates. -/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Tactic

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATDirectionError
set_option autoImplicit false

open NormedSpace
open scoped InnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem unit_le (x : V) : ‖normalize x‖≤1 := by
  by_cases h : x=0
  · simp [h]
  · exact (norm_normalize h).le

/-- Relative error is measured against the original vector, before normalization. -/
theorem normalize_dist {x y : V} (hx : x≠0) :
    ‖normalize x-normalize y‖≤2*‖x-y‖/‖x‖ := by
  have eq : ‖x‖ • (normalize x-normalize y)=(x-y)+(‖y‖-‖x‖) • normalize y := by
    rw [smul_sub,sub_smul,norm_smul_normalize,norm_smul_normalize]
    abel
  have small : ‖(‖y‖-‖x‖) • normalize y‖≤‖x-y‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_sub_comm]
    exact (mul_le_mul_of_nonneg_left (unit_le y) (abs_nonneg _)).trans (by simpa using abs_norm_sub_norm_le x y)
  apply (le_div_iff₀ (norm_pos_iff.mpr hx)).2
  rw [mul_comm,←Real.norm_of_nonneg (norm_nonneg x),←norm_smul,eq]
  exact (norm_add_le ..).trans (by linarith)

noncomputable def cosineSq (x y : V) : ℝ := (inner ℝ (normalize x) (normalize y))^2

theorem cosine_bounds (x y : V) : 0≤cosineSq x y ∧ cosineSq x y≤1 := by
  have ab := (abs_real_inner_le_norm (normalize x) (normalize y)).trans
    (by simpa using mul_le_mul (unit_le _) (unit_le _) (norm_nonneg _) zero_le_one)
  exact ⟨sq_nonneg _,by unfold cosineSq; nlinarith [sq_abs (inner ℝ (normalize x) (normalize y)),
    mul_self_le_mul_self (abs_nonneg _) ab]⟩

theorem quotient (x y : V) : cosineSq x y=(inner ℝ x y)^2/(‖x‖^2*‖y‖^2) := by
  simp only [cosineSq,NormedSpace.normalize,real_inner_smul_left,real_inner_smul_right,mul_pow,inv_pow,div_eq_mul_inv,mul_inv_rev]
  ring

theorem normalized_error (x y u v : V) :
    |cosineSq x y-cosineSq u v|≤2*(‖normalize x-normalize u‖+‖normalize y-normalize v‖) := by
  let a := normalize x
  let b := normalize y
  let c := normalize u
  let d := normalize v
  have one (i j : V) : |inner ℝ (normalize i) (normalize j)|≤1 :=
    (abs_real_inner_le_norm _ _).trans (by simpa using mul_le_mul (unit_le _) (unit_le _) (norm_nonneg _) zero_le_one)
  have diff : |inner ℝ a b-inner ℝ c d|≤‖a-c‖+‖b-d‖ := by
    have e : inner ℝ a b-inner ℝ c d=inner ℝ (a-c) b+inner ℝ c (b-d) := by
      rw [inner_sub_left,inner_sub_right]; ring
    rw [e]
    apply (abs_add_le ..).trans
    have left : |inner ℝ (a-c) b|≤‖a-c‖ := (abs_real_inner_le_norm _ _).trans
      (by simpa using mul_le_mul_of_nonneg_left (unit_le y) (norm_nonneg (a-c)))
    have right : |inner ℝ c (b-d)|≤‖b-d‖ := (abs_real_inner_le_norm _ _).trans
      (by simpa using mul_le_mul_of_nonneg_right (unit_le u) (norm_nonneg (b-d)))
    exact add_le_add left right
  have sum : |inner ℝ a b+inner ℝ c d|≤2 :=
    (abs_add_le ..).trans (by linarith [show |inner ℝ a b|≤1 from one x y,show |inner ℝ c d|≤1 from one u v])
  change |(inner ℝ a b)^2-(inner ℝ c d)^2|≤_
  rw [sq_sub_sq,abs_mul,mul_comm]
  calc
    _ ≤ (‖a-c‖+‖b-d‖)*2 := mul_le_mul diff sum (abs_nonneg _) (by positivity)
    _ = _ := mul_comm ..

theorem relative_error {x y u v : V} {η : ℝ} (hx : x≠0) (hy : y≠0)
    (hu : ‖x-u‖≤η*‖x‖) (hv : ‖y-v‖≤η*‖y‖) : |cosineSq x y-cosineSq u v|≤8*η := by
  have atEnd {a b : V} (h : a≠0) (err : ‖a-b‖≤η*‖a‖) : ‖normalize a-normalize b‖≤2*η := by
    apply (normalize_dist h).trans
    apply (div_le_iff₀ (norm_pos_iff.mpr h)).2
    linarith
  exact (normalized_error x y u v).trans (by linarith [atEnd hx hu,atEnd hy hv])

/-- An error in the angle itself, measured in radians, has coefficient one. -/
theorem radian_error (x y u v : V) :
    |cosineSq x y-cosineSq u v| ≤
      |InnerProductGeometry.angle x y-InnerProductGeometry.angle u v| := by
  have eq (a b : V) : cosineSq a b = Real.cos (InnerProductGeometry.angle a b)^2 := by
    rw [quotient,InnerProductGeometry.cos_angle,div_pow,mul_pow]
  rw [eq,eq]
  let a := InnerProductGeometry.angle x y
  let b := InnerProductGeometry.angle u v
  have h := Real.abs_cos_sub_cos_le (2*a) (2*b)
  rw [Real.cos_two_mul,Real.cos_two_mul,
    show 2*Real.cos a^2-1-(2*Real.cos b^2-1)=2*(Real.cos a^2-Real.cos b^2) by ring,
    ←mul_sub,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  change |Real.cos a^2-Real.cos b^2|≤|a-b|
  linarith


end D5.S3.Geometry.AngularReadouts.KleinOctantSATDirectionError
