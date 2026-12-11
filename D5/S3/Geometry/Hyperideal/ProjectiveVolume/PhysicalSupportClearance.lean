/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/PhysicalSupportClearance
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/PhysicalSupportClearance
   mirror-E: none(waiver:scoped-research-bridge)
   anchors: []
   utility: none
   digest: Exact radial clearance of inactive spacelike supports and a uniform bound on a physical edge interval. -/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith


namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.PhysicalSupportClearance
open Real

private theorem sinh_nn {x : ℝ} (h : 0 ≤ x) : 0 ≤ sinh x := by
  rw [Real.sinh_eq]
  exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) (by norm_num)

private theorem sinh_pp {x : ℝ} (h : 0 < x) : 0 < sinh x := by
  rw [Real.sinh_eq]
  exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))) (by norm_num)

private theorem cosh_ge_one (x : ℝ) : 1 ≤ cosh x := by
  have h := Real.cosh_sq x
  have p := Real.cosh_pos x
  by_contra! q
  have := mul_pos (sub_pos.mpr q) (show 0 < 1+cosh x by linarith)
  nlinarith only [this, h, sq_nonneg (sinh x)]

/-- The coefficient of the point-normal pairing on the worst radial ray
is positive exactly before the radius reaches the spacelike support. -/
theorem sharp_radial_cutoff (h r : ℝ) (hh : 0 < h) (hr : 0 ≤ r) :
    0 < h*cosh r - sqrt (1+h^2)*sinh r ↔ sinh r < h := by
  have hs : 0 ≤ sinh r := sinh_nn hr
  have hc := cosh_pos r
  have ht : 0 ≤ sqrt (1+h^2) := sqrt_nonneg _
  have hsq : (sqrt (1+h^2))^2 = 1+h^2 := sq_sqrt (by positivity)
  have heq : (h*cosh r)^2 - (sqrt (1+h^2)*sinh r)^2 = h^2 - (sinh r)^2 := by
    rw [mul_pow,mul_pow,hsq,cosh_sq]
    ring
  have hp : sqrt (1+h^2)*sinh r ≥ 0 := mul_nonneg ht hs
  have hq : h*cosh r > 0 := mul_pos hh hc
  constructor
  · intro hin
    have hz := mul_pos hin (show 0 < h*cosh r+sqrt (1+h^2)*sinh r by linarith)
    have hz' : 0 < h^2-(sinh r)^2 := by nlinarith only [hz,heq]
    by_contra! hn
    have := mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ sinh r+h by linarith)
    nlinarith only [this,hz']
  · intro hin
    have hz := mul_pos (sub_pos.mpr hin) (show 0 < h+sinh r by linarith)
    by_contra! hn
    have hz' := mul_nonpos_of_nonpos_of_nonneg hn
      (show 0 ≤ h*cosh r+sqrt (1+h^2)*sinh r by linarith)
    nlinarith only [hz,hz',heq]

theorem all_supported_radial_rays (h r a : ℝ) (hh : 0 < h) (hr : 0 ≤ r)
    (ha : -sqrt (1+h^2) ≤ a) (hcut : sinh r < h) :
    0 < h*cosh r + a*sinh r := by
  have hs : 0 ≤ sinh r := sinh_nn hr
  have hc := (sharp_radial_cutoff h r hh hr).2 hcut
  have := mul_le_mul_of_nonneg_right ha hs
  linarith

open scoped BigOperators

/-- In the actual rest frame centered at the hyperboloid point, the normal
is (-h,N) and the spherical radial point is (cosh r,sinh r · w). This
endpoint proves the sharp cutoff on *all* unit tangent directions, not
just an assumed scalar majorant for a particular ray. -/
theorem rest_sphere_clearance (h r : ℝ) (N : Fin 3 → ℝ)
    (hh : 0 < h) (hr : 0 ≤ r) (hN : (∑ i, N i ^ 2) = 1+h^2) :
    (∀ w : Fin 3 → ℝ, (∑ i, w i ^ 2) = 1 →
      0 < h*cosh r + (∑ i, w i * N i)*sinh r) ↔ sinh r < h := by
  let S := sqrt (1+h^2)
  have hS : 0 < S := sqrt_pos.mpr (by positivity)
  have hSs : S^2 = 1+h^2 := sq_sqrt (by positivity)
  constructor
  · intro hall
    let w : Fin 3 → ℝ := fun i => (-N i) * S⁻¹
    have hw : (∑ i, w i ^ 2) = 1 := by
      simp only [w, mul_pow, neg_sq, ← Finset.sum_mul, hN, ← hSs]
      field_simp
    have hdot : (∑ i, w i * N i) = -S := by
      calc
        (∑ i, w i * N i) = ∑ i, (-(N i ^ 2)) * S⁻¹ := by
          apply Finset.sum_congr rfl
          intro i _
          simp only [w]
          ring
        _ = -S := by
          rw [← Finset.sum_mul, Finset.sum_neg_distrib, hN, ← hSs]
          field_simp
    have hp := hall w hw
    rw [hdot] at hp
    exact (sharp_radial_cutoff h r hh hr).1 (by linarith)
  · intro hcut w hw
    have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w N
    rw [hw,hN,one_mul,← hSs] at hc
    have ha : -S ≤ (∑ i, w i * N i) := by
      by_contra! hb
      have hp := mul_pos (show 0 < -(∑ i, w i * N i)-S by linarith)
        (show 0 < -(∑ i, w i * N i)+S by linarith)
      nlinarith only [hc,hp]
    exact all_supported_radial_rays h r _ hh hr ha hcut

/-- Interval margins from the two hyperbolic endpoint pairings. -/
theorem interpolated_margin (m h₀ h₁ u v : ℝ)
    (hm : 0 ≤ m) (h₀m : m ≤ h₀) (h₁m : m ≤ h₁) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hL : 0 < u+v) :
    m / cosh ((u+v)/2) ≤ (sinh v*h₀+sinh u*h₁)/sinh (u+v) := by
  have a : 0 ≤ sinh u := sinh_nn hu
  have b : 0 ≤ sinh v := sinh_nn hv
  have c : 0 < sinh (u+v) := sinh_pp hL
  have d : 0 < cosh ((u+v)/2) := cosh_pos _
  have k := add_le_add (mul_le_mul_of_nonneg_left h₀m b) (mul_le_mul_of_nonneg_left h₁m a)
  have half : (u+v)/2 + (u+v)/2 = u+v := by ring
  have halfo : 0 < sinh ((u+v)/2) := by
    have hp : 0 < (u+v)/2 := by linarith
    exact sinh_pp hp
  have su : sinh ((u+v)/2+(u-v)/2) = sinh u := by congr 1; ring
  have sv : sinh ((u+v)/2-(u-v)/2) = sinh v := by congr 1; ring
  rw [sinh_add] at su
  rw [sinh_sub] at sv
  have sum : sinh u+sinh v = 2*sinh ((u+v)/2)*cosh ((u-v)/2) := by linarith
  have two : sinh (u+v) = 2*sinh ((u+v)/2)*cosh ((u+v)/2) := by
    calc
      sinh (u+v) = sinh ((u+v)/2+(u+v)/2) := by rw [half]
      _ = _ := by rw [sinh_add]; ring
  have lo := cosh_ge_one ((u-v)/2)
  have le : 2 * sinh ((u+v)/2) * m ≤ sinh v*h₀+sinh u*h₁ := by
    have hnm := mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (2:ℝ)) halfo.le) hm
    have hmul := mul_le_mul_of_nonneg_left lo hnm
    nlinarith only [hmul,k,congrArg (·*m) sum]
  apply (div_le_div_iff₀ d c).2
  rw [two]
  calc
    m*(2*sinh ((u+v)/2)*cosh ((u+v)/2)) =
        (2*sinh ((u+v)/2)*m)*cosh ((u+v)/2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right le d.le

/-- Equal endpoint supports attain the interval bound exactly at midpoint. -/
theorem midpoint_attains (m a : ℝ) (ha : 0 < a) :
    (sinh a*m+sinh a*m)/sinh (a+a) = m/cosh a := by
  have hp : 0 < sinh a := sinh_pp ha
  have hc : 0 < cosh a := cosh_pos _
  rw [sinh_add]
  have hd : sinh a * cosh a + cosh a * sinh a ≠ 0 := by
    exact ne_of_gt (add_pos (mul_pos hp hc) (mul_pos hc hp))
  apply (div_eq_div_iff hd hc.ne').2
  ring

#print axioms sharp_radial_cutoff
#print axioms all_supported_radial_rays
#print axioms rest_sphere_clearance
#print axioms interpolated_margin
#print axioms midpoint_attains
end D5.S3.Geometry.Hyperideal.ProjectiveVolume.PhysicalSupportClearance
