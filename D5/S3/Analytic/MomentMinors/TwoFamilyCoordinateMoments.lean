/- GID: D5/S3/Analytic/MomentMinors/TwoFamilyCoordinateMoments
   generality: G
   mirror-B: D5/B/S3/Analytic/MomentMinors/TwoFamilyCoordinateMoments
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Weighted two-family recovery from one cubic slice and quadratic cross moments. -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Omega original.

One two-coordinate cubic slice and quadratic cross probes to those two
coordinates determine two weighted real families on an arbitrary index. -/

namespace D5.S3.Analytic.MomentMinors.TwoFamilyCoordinateMoments

variable {I : Type*}

/-- Two coordinate families with their respective real weights. -/
structure Family (I : Type*) where
  left : I → ℝ
  right : I → ℝ
  weightLeft : ℝ
  weightRight : ℝ

/-- Exchange the two weighted families. -/
def Family.swap (P : Family I) : Family I :=
  ⟨P.right, P.left, P.weightRight, P.weightLeft⟩

/-- Coordinate moment of degree `m`. -/
def Family.axis (P : Family I) (m : ℕ) (i : I) : ℝ :=
  P.weightLeft * (P.left i)^m + P.weightRight * (P.right i)^m

/-- Moment of the signed two-coordinate sum. -/
def Family.pair (P : Family I) (m : ℕ) (i j : I) (s : ℝ) : ℝ :=
  P.weightLeft * (P.left i+s*P.left j)^m + P.weightRight * (P.right i+s*P.right j)^m

/-- Determinant of the chosen coordinate slice. -/
def Family.minor (P : Family I) (i j : I) : ℝ :=
  P.left i*P.right j - P.right i*P.left j

/-- Agree on quadratic coordinates and cross probes to the two anchor
coordinates, and on the cubic axes and both pair labels in that slice. -/
def SameReadout (i j : I) (P Q : Family I) : Prop :=
  (∀ k, P.axis 2 k = Q.axis 2 k) ∧
  (∀ k, P.pair 2 i k 1 = Q.pair 2 i k 1) ∧
  (∀ k, P.pair 2 j k 1 = Q.pair 2 j k 1) ∧
  P.axis 3 i = Q.axis 3 i ∧ P.axis 3 j = Q.axis 3 j ∧
  P.pair 3 i j 1 = Q.pair 3 i j 1 ∧ P.pair 3 i j (-1) = Q.pair 3 i j (-1)

private def second (P : Family I) (i j : I) : ℝ :=
  P.weightLeft * P.left i * P.left j + P.weightRight * P.right i * P.right j

private def third (P : Family I) (i j k : I) : ℝ :=
  P.weightLeft * P.left i * P.left j * P.left k +
    P.weightRight * P.right i * P.right j * P.right k

private theorem recover_cross {P Q : Family I} {i : I} (h : ∀ k, P.axis 2 k = Q.axis 2 k)
    (hp : ∀ k, P.pair 2 i k 1 = Q.pair 2 i k 1) :
    ∀ k, second P i k = second Q i k := by
  intro k
  have e₁ := h i
  have e₂ := h k
  have e₃ := hp k
  simp only [Family.axis, Family.pair] at e₁ e₂ e₃
  unfold second
  linear_combination (e₃ - e₁ - e₂)/2

private theorem diag_third (P : Family I) (i : I) : third P i i i = P.axis 3 i := by
  unfold third Family.axis
  ring

private theorem recover_third {P Q : Family I} {i j : I} (h : SameReadout i j P Q) :
    third P i i i = third Q i i i ∧ third P i i j = third Q i i j ∧
      third P i j j = third Q i j j ∧ third P j j j = third Q j j j := by
  obtain ⟨_, _, _, hi, hj, hp, hm⟩ := h
  refine ⟨by simpa only [diag_third] using hi, ?_, ?_, by simpa only [diag_third] using hj⟩
  · unfold third
    simp only [Family.axis, Family.pair] at hj hp hm
    linear_combination (hp - hm - 2*hj)/6
  · unfold third
    simp only [Family.axis, Family.pair] at hi hp hm
    linear_combination (hp + hm - 2*hi)/6

private theorem second_det (P : Family I) (i j : I) :
    second P i i * second P j j - (second P i j)^2 =
      P.weightLeft*P.weightRight*(P.minor i j)^2 := by
  unfold second Family.minor
  ring

private def pencil (P : Family I) (i j : I) (r s t : ℝ) : ℝ :=
  (r*third P i i i+s*third P i i j-t*second P i i) *
    (r*third P i j j+s*third P j j j-t*second P j j) -
      (r*third P i i j+s*third P i j j-t*second P i j)^2

private theorem pencil_factor (P : Family I) (i j : I) (r s t : ℝ) :
    pencil P i j r s t =
      (P.weightLeft*P.weightRight*(P.minor i j)^2) *
      ((r*P.left i+s*P.left j-t)*(r*P.right i+s*P.right j-t)) := by
  unfold pencil second third Family.minor
  ring

private theorem slice_products {P Q : Family I} {i j : I}
    (hu : P.weightLeft ≠ 0) (hv : P.weightRight ≠ 0)
    (hminor : P.minor i j ≠ 0) (h : SameReadout i j P Q) :
    ∀ r s t : ℝ, (r*P.left i+s*P.left j-t)*(r*P.right i+s*P.right j-t) =
      (r*Q.left i+s*Q.left j-t)*(r*Q.right i+s*Q.right j-t) := by
  have hi := recover_cross h.1 h.2.1
  have hj := recover_cross h.1 h.2.2.1
  obtain ⟨hiii, hiij, hijj, hjjj⟩ := recover_third h
  have hdet : P.weightLeft*P.weightRight*(P.minor i j)^2 =
      Q.weightLeft*Q.weightRight*(Q.minor i j)^2 := by
    rw [← second_det, ← second_det, hi i, hi j, hj j]
  intro r s t
  have he : pencil P i j r s t = pencil Q i j r s t := by
    simp only [pencil, hiii, hiij, hijj, hjjj, hi, hj]
  rw [pencil_factor, pencil_factor, ← hdet] at he
  exact mul_left_cancel₀
    (mul_ne_zero (mul_ne_zero hu hv) (pow_ne_zero _ hminor)) he

private theorem unordered_of_products {a b c d : ℝ}
    (h : ∀ t : ℝ, (a-t)*(b-t) = (c-t)*(d-t)) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hzero := h 0
  have hone := h 1
  have hsum : a+b = c+d := by linear_combination hzero - hone
  have ha := h a
  rw [sub_self, zero_mul, eq_comm, mul_eq_zero] at ha
  rcases ha with ha | ha
  · left
    have he := sub_eq_zero.mp ha
    exact ⟨he.symm, by linarith⟩
  · right
    have he := sub_eq_zero.mp ha
    exact ⟨he.symm, by linarith⟩

private theorem slice_of_products {a b c d e f g h : ℝ}
    (hleft : (a = e ∧ c = g) ∨ (a = g ∧ c = e))
    (hright : (b = f ∧ d = h) ∨ (b = h ∧ d = f))
    (hsum : (a+b)*(c+d) = (e+f)*(g+h)) :
    (a = e ∧ b = f ∧ c = g ∧ d = h) ∨
      (a = g ∧ b = h ∧ c = e ∧ d = f) := by
  rcases hleft with ⟨r,s⟩ | ⟨r,s⟩ <;> rcases hright with ⟨t,u⟩ | ⟨t,u⟩
  · exact Or.inl ⟨r,t,s,u⟩
  · rw [← r, ← s, ← t, ← u] at hsum
    have hz : (a-c)*(b-d) = 0 := by linear_combination -hsum
    rcases mul_eq_zero.mp hz with hz | hz
    · have hh := sub_eq_zero.mp hz
      exact Or.inr ⟨hh.trans s,t,hh.symm.trans r,u⟩
    · have hh := sub_eq_zero.mp hz
      exact Or.inl ⟨r,hh.trans u,s,hh.symm.trans t⟩
  · rw [← r, ← s, ← t, ← u] at hsum
    have hz : (a-c)*(b-d) = 0 := by linear_combination -hsum
    rcases mul_eq_zero.mp hz with hz | hz
    · have hh := sub_eq_zero.mp hz
      exact Or.inl ⟨hh.trans s,t,hh.symm.trans r,u⟩
    · have hh := sub_eq_zero.mp hz
      exact Or.inr ⟨r,hh.trans u,s,hh.symm.trans t⟩
  · exact Or.inr ⟨r,t,s,u⟩

private theorem ordered_recovery {P Q : Family I} {i j : I}
    (hu : P.weightLeft ≠ 0) (hv : P.weightRight ≠ 0) (hminor : P.minor i j ≠ 0)
    (hxi : P.left i = Q.left i) (hxj : P.left j = Q.left j)
    (hyi : P.right i = Q.right i) (hyj : P.right j = Q.right j)
    (hi : ∀ k, second P i k = second Q i k)
    (hj : ∀ k, second P j k = second Q j k) : P = Q := by
  have hii := hi i
  have hij := hi j
  have hjj := hj j
  simp only [second, ← hxi, ← hxj, ← hyi, ← hyj] at hii hij hjj
  have hu' : P.weightLeft = Q.weightLeft := by
    have h : (P.weightLeft-Q.weightLeft)*(P.minor i j)^2 = 0 := by
      unfold Family.minor
      linear_combination (P.right j)^2*hii - 2*P.right i*P.right j*hij + (P.right i)^2*hjj
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (pow_ne_zero _ hminor))
  have hv' : P.weightRight = Q.weightRight := by
    have h : (P.weightRight-Q.weightRight)*(P.minor i j)^2 = 0 := by
      unfold Family.minor
      linear_combination (P.left j)^2*hii - 2*P.left i*P.left j*hij + (P.left i)^2*hjj
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (pow_ne_zero _ hminor))
  have hl (k : I) : P.left k = Q.left k := by
    have hik := hi k
    have hjk := hj k
    simp only [second, ← hxi, ← hxj, ← hyi, ← hyj, ← hu', ← hv'] at hik hjk
    have h : (P.left k-Q.left k)*(P.weightLeft*P.minor i j) = 0 := by
      unfold Family.minor
      linear_combination P.right j*hik - P.right i*hjk
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (mul_ne_zero hu hminor))
  have hr (k : I) : P.right k = Q.right k := by
    have hik := hi k
    have hjk := hj k
    simp only [second, ← hxi, ← hxj, ← hyi, ← hyj, ← hu', ← hv'] at hik hjk
    have h : (P.right k-Q.right k)*(P.weightRight*P.minor i j) = 0 := by
      unfold Family.minor
      linear_combination P.left i*hjk - P.left j*hik
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (mul_ne_zero hv hminor))
  have hl' := funext hl
  have hr' := funext hr
  cases P
  cases Q
  simp_all

private theorem second_swap (P : Family I) (i j : I) : second P.swap i j = second P i j := by
  unfold second Family.swap
  exact add_comm _ _

/-- A nondegenerate weighted pair is determined up to exchange by the
selected cubic slice and quadratic cross moments. Rival weights are arbitrary. -/
theorem recover (i j : I) (P Q : Family I) (hu : P.weightLeft ≠ 0) (hv : P.weightRight ≠ 0)
    (hminor : P.minor i j ≠ 0) (h : SameReadout i j P Q) : P = Q ∨ P = Q.swap := by
  have hi := recover_cross h.1 h.2.1
  have hj := recover_cross h.1 h.2.2.1
  have hp := slice_products hu hv hminor h
  have hleft := unordered_of_products (fun t => by simpa using hp 1 0 t)
  have hright := unordered_of_products (fun t => by simpa using hp 0 1 t)
  have hsum : (P.left i+P.left j)*(P.right i+P.right j) =
      (Q.left i+Q.left j)*(Q.right i+Q.right j) := by simpa using hp 1 1 0
  rcases slice_of_products hleft hright hsum with ⟨hxi,hxj,hyi,hyj⟩ | ⟨hxi,hxj,hyi,hyj⟩
  · exact Or.inl (ordered_recovery hu hv hminor hxi hxj hyi hyj hi hj)
  · exact Or.inr (ordered_recovery hu hv hminor hxi hxj hyi hyj
      (fun k => (hi k).trans (second_swap Q i k).symm)
      (fun k => (hj k).trans (second_swap Q j k).symm))

end D5.S3.Analytic.MomentMinors.TwoFamilyCoordinateMoments
