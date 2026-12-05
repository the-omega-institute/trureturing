/- GID: D5/S3/Quantum/AURICOmega/LabelledQubit/CriticalDrift
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/LabelledQubit/CriticalDrift
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The critical three-row noise forces a quantitative negative logarithmic drift above a band. -/

import D5.S3.Quantum.AURICOmega.LabelledQubit.Dynamics
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace D5.S3.Quantum.AURICOmega.LabelledQubit
noncomputable section

/-- Critical log multiplier in units of log 2. -/
def freeLogUnit (i j : Row) : ℝ := if i = j then 1 else -(1 / 2)

def correctedNoise (i prev next : Row) : ℝ :=
  (freeLogUnit i prev - 4 * freeLogUnit i next) / 3

private theorem moments (i prev : Row) :
    (∑ j, rowWeight prev j = 1) ∧
    (∑ j, rowWeight prev j * correctedNoise i prev j = 0) ∧
    3 / 4 ≤ ∑ j, rowWeight prev j * (correctedNoise i prev j)^2 := by
  fin_cases i <;> fin_cases prev <;>
    norm_num [Fin.sum_univ_three, rowWeight, correctedNoise, freeLogUnit]

private theorem noise_bounds (i p j : Row) :
    -(2 : ℝ) ≤ correctedNoise i p j ∧ correctedNoise i p j ≤ 2 := by
  fin_cases i <;> fin_cases p <;> fin_cases j <;>
    norm_num [correctedNoise, freeLogUnit]

/-- A quadratic logarithm bound with an elementary uniform remainder. -/
private theorem log_quadratic {r : ℝ} (hp : 0 < r) (hu : r ≤ 2) :
    Real.log r ≤ (r - 1) - (r - 1)^2 / 9 := by
  let v := Real.sqrt r
  have hv : 0 < v := Real.sqrt_pos.2 hp
  have hs : v^2 = r := Real.sq_sqrt hp.le
  have hlog : Real.log r = 2 * Real.log v := by rw [← hs, Real.log_pow]; norm_num
  have h := Real.log_le_sub_one_of_pos hv
  have hsmall : (v+1)^2 ≤ 9 := by nlinarith
  have hsq := mul_nonneg (sq_nonneg (v-1)) (sub_nonneg.mpr hsmall)
  rw [hlog, ← hs]
  nlinarith

private theorem log_step {y x u : ℝ} (hy : 0 < y) (hx : -(y/2) ≤ x)
    (hx' : x ≤ y) (hu : 0 ≤ u) :
    Real.log (y+x+u) ≤ Real.log y + x/y - x^2/(9*y^2) + 2*u/y := by
  have hyx : 0 < y+x := by linarith
  have h₁ := log_quadratic (div_pos hyx hy) ((div_le_iff₀ hy).2 (by linarith))
  rw [Real.log_div hyx.ne' hy.ne'] at h₁
  have h₂ := Real.log_le_sub_one_of_pos (div_pos (show 0 < y+x+u by linarith) hyx)
  rw [Real.log_div (by linarith) hyx.ne'] at h₂
  have h₃ : u / (y+x) ≤ 2*u/y := by
    rw [div_le_div_iff₀ hyx hy]
    nlinarith [mul_nonneg hu (show 0 ≤ y + 2*x by linarith)]
  have e₁ : (y+x)/y - 1 = x/y := by field_simp; ring
  have e₂ : (y+x+u)/(y+x) - 1 = u/(y+x) := by field_simp; ring
  rw [e₁] at h₁
  rw [e₂] at h₂
  have eq : (x/y)^2 / 9 = x^2 / (9*y^2) := by ring
  linarith

/-- For any history-selected coordinate, preceding row, and three error costs
at most a²/(48y), the next-row expectation loses at least a²/(24y²).
Here a=log 2 for the critical Bloch amplitudes. -/
theorem corrected_log_drift (i p : Row) (a y : ℝ) (ha : 0 < a) (hy : 4*a ≤ y)
    (u : Row → ℝ) (hu : ∀ j, 0 ≤ u j ∧ u j ≤ a^2/(48*y)) :
    (∑ j, rowWeight p j * Real.log (y + a * correctedNoise i p j + u j)) ≤
    Real.log y - a^2/(24*y^2) := by
  have hy' : 0 < y := by linarith
  let ξ := correctedNoise i p
  obtain ⟨hs, hm, hv⟩ := moments i p
  change (∑ j, rowWeight p j * ξ j) = 0 at hm
  change 3 / 4 ≤ ∑ j, rowWeight p j * (ξ j)^2 at hv
  have hper (j : Row) :
      Real.log (y + a*ξ j + u j) ≤
        (Real.log y + a^2/(24*y^2)) + (a/y) * ξ j - (a^2/(9*y^2))*(ξ j)^2 := by
    have h := noise_bounds i p j
    change -2 ≤ ξ j ∧ ξ j ≤ 2 at h
    have step := log_step hy' (x := a*ξ j) (u := u j)
      (by nlinarith [mul_le_mul_of_nonneg_left h.1 ha.le])
      (by nlinarith [mul_le_mul_of_nonneg_left h.2 ha.le]) (hu j).1
    have err : 2*u j/y ≤ a^2/(24*y^2) := by
      have hup := (le_div_iff₀ (by positivity : 0 < 48*y)).1 (hu j).2
      rw [div_le_div_iff₀ hy' (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hup) hy'.le]
    linarith only [step, err, (show a * ξ j / y = (a/y)*ξ j by ring),
      (show (a*ξ j)^2/(9*y^2) = (a^2/(9*y^2))*(ξ j)^2 by ring)]
  have hw (j : Row) : 0 ≤ rowWeight p j := by unfold rowWeight; split <;> norm_num
  have he := Finset.sum_le_sum (s := Finset.univ) (fun j _ => mul_le_mul_of_nonneg_left (hper j) (hw j))
  simp_rw [mul_sub, mul_add] at he
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul] at he
  have hfactor (b : ℝ) (f : Row → ℝ) :
      (∑ j, rowWeight p j * (b*f j)) = b * ∑ j, rowWeight p j * f j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [hs, one_mul, hfactor, hfactor, hm, mul_zero, add_zero] at he
  have hn := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ a^2/(9*y^2))
  have eh : a^2/(9*y^2) * (3/4) = a^2/(12*y^2) := by ring
  have ek : a^2/(12*y^2) = 2*(a^2/(24*y^2)) := by ring
  linarith

end
end D5.S3.Quantum.AURICOmega.LabelledQubit
