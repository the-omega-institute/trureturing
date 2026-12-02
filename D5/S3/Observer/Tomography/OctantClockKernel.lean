/- GID: D5/S3/Observer/Tomography/OctantClockKernel
   generality: G
   mirror-B: D5/B/S3/Observer/Tomography/OctantClockKernel
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Rest and eight signed velocities leave exactly the traceless spatial diagonal
   undetermined in a quadratic clock. Two coordinate probes determine it. -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace D5.S3.Observer.Tomography.OctantClockKernel

/-- Coefficient differences between two squared clock rates in fixed coordinates.
The off-diagonal spatial entries are the coefficients of the symmetric matrix. -/
structure Coefficients where
  rest : ℝ
  bx : ℝ
  by_ : ℝ
  bz : ℝ
  xx : ℝ
  yy : ℝ
  zz : ℝ
  xy : ℝ
  xz : ℝ
  yz : ℝ

/-- Difference of the quadratic clock rates at the velocity with components x,y,z. -/
noncomputable def rate (c : Coefficients) (x y z : ℝ) : ℝ :=
  c.rest + 2 * (c.bx*x + c.by_*y + c.bz*z)
    - (c.xx*x^2 + c.yy*y^2 + c.zz*z^2 + 2*(c.xy*x*y + c.xz*x*z + c.yz*y*z))

/-- Vanishing readings at rest and for all eight independent choices of velocity signs. -/
def octantDark (c : Coefficients) (s : ℝ) : Prop :=
  rate c 0 0 0 = 0 ∧ ∀ i j k : Bool,
    rate c (if i then s else -s) (if j then s else -s) (if k then s else -s) = 0

/-- A coefficient difference supported on a traceless spatial diagonal. -/
def traceFreeDiagonal (c : Coefficients) : Prop :=
  c.rest = 0 ∧ c.bx = 0 ∧ c.by_ = 0 ∧ c.bz = 0 ∧ c.xy = 0 ∧
    c.xz = 0 ∧ c.yz = 0 ∧ c.xx+c.yy+c.zz = 0

/-- The full kernel of the rest-and-octant observation and its removal by two axis readings.
The speed may have either sign; it must be nonzero. -/
theorem octant_clock_kernel_and_two_axis_recovery (c : Coefficients) (s : ℝ) (hs : s ≠ 0) :
    (octantDark c s ↔ traceFreeDiagonal c) ∧
    (octantDark c s ∧ rate c s 0 0 = 0 ∧ rate c 0 s 0 = 0 ↔
      traceFreeDiagonal c ∧ c.xx = 0 ∧ c.yy = 0 ∧ c.zz = 0) := by
  have kernel : octantDark c s ↔ traceFreeDiagonal c := by
    constructor
    · rintro ⟨h0, h⟩
      simp [rate] at h0
      have hppp := h true true true
      have hppm := h true true false
      have hpmp := h true false true
      have hpmm := h true false false
      have hmpp := h false true true
      have hmpm := h false true false
      have hmmp := h false false true
      have hmmm := h false false false
      simp only [Bool.false_eq_true, ite_false, ite_true, rate] at hppp hppm hpmp hpmm hmpp hmpm hmmp hmmm
      have lin (a : ℝ) (ha : s*a = 0) : a = 0 := (mul_eq_zero.mp ha).resolve_left hs
      have quad (a : ℝ) (ha : s^2*a = 0) : a = 0 := (mul_eq_zero.mp ha).resolve_left (pow_ne_zero _ hs)
      refine ⟨h0, lin _ ?_, lin _ ?_, lin _ ?_, quad _ ?_, quad _ ?_, quad _ ?_, quad _ ?_⟩
      · linear_combination (hppp + hppm + hpmp + hpmm - hmpp - hmpm - hmmp - hmmm) / 16
      · linear_combination (hppp + hppm - hpmp - hpmm + hmpp + hmpm - hmmp - hmmm) / 16
      · linear_combination (hppp - hppm + hpmp - hpmm + hmpp - hmpm + hmmp - hmmm) / 16
      · linear_combination (-hppp - hppm + hpmp + hpmm + hmpp + hmpm - hmmp - hmmm) / 16
      · linear_combination (-hppp + hppm - hpmp + hpmm + hmpp - hmpm + hmmp - hmmm) / 16
      · linear_combination (-hppp + hppm + hpmp - hpmm - hmpp + hmpm + hmmp - hmmm) / 16
      · linear_combination h0 - (hppp + hppm + hpmp + hpmm + hmpp + hmpm + hmmp + hmmm) / 8
    · rintro ⟨ha, hx, hy, hz, hxy, hxz, hyz, ht⟩
      constructor
      · simpa [rate] using ha
      · intro i j k
        cases i <;> cases j <;> cases k <;>
          simp [rate, ha, hx, hy, hz, hxy, hxz, hyz] <;>
          linear_combination -(s^2)*ht
  refine ⟨kernel, ?_⟩
  constructor
  · rintro ⟨h, hx, hy⟩
    have ht := kernel.mp h
    obtain ⟨ha, hb, hc, _, _, _, _, htrace⟩ := ht
    simp [rate, ha, hb, hc, hs] at hx hy
    exact ⟨kernel.mp h, hx, hy, by linarith⟩
  · rintro ⟨ht, hx, hy, _⟩
    have h := kernel.mpr ht
    obtain ⟨ha, hb, hc, _, _, _, _, _⟩ := ht
    exact ⟨h, by simp [rate, ha, hb, hx], by simp [rate, ha, hc, hy]⟩

end D5.S3.Observer.Tomography.OctantClockKernel
