import D5.S3.TotalVariation.Asymptotics.StatLeanFourierCore
namespace NativeSlotMoment
open Real MeasureTheory Set StatLean.HypothesisTesting
noncomputable section

def kernel (t : ℝ) := (1-cos t)/t^2

theorem half (t : ℝ) : kernel t = (1/2)* (sin ((1/2)*t)/((1/2)*t))^2 := by
  unfold kernel
  have h := Real.cos_two_mul_eq_one_sub ((1/2)*t)
  rw [show 2*((1/2)*t)=t by ring] at h
  rw [h]
  ring

theorem integrable : Integrable kernel := by
  simp_rw [show kernel = fun t => (1/2)* (sin ((1/2)*t)/((1/2)*t))^2 from funext half]
  exact (integrable_sin_div_sq.comp_mul_left' (by norm_num : (1/2:ℝ) ≠ 0)).const_mul _

theorem mass : (∫ t in Ioi (0:ℝ), kernel t) = π/2 := by
  have e : (fun t : ℝ => kernel |t|) = kernel := by
    funext t
    simp [kernel]
  have h := integral_comp_abs (f := kernel)
  rw [e] at h
  have a : (∫ t : ℝ, kernel t) = π := by
    rw [show kernel = fun t => (1/2)* (sin ((1/2)*t)/((1/2)*t))^2 from funext half,
      integral_const_mul,Measure.integral_comp_mul_left (fun t : ℝ => (sin t/t)^2) (1/2),
      integral_sin_div_sq,smul_eq_mul]
    norm_num
    ring
  rw [a] at h
  linarith

theorem shift (x : ℝ) (hx : 0 < x)
    (h : IntegrableOn (fun t => kernel t * log t) (Ioi (0:ℝ))) :
    (∫ t in Ioi (0:ℝ), kernel t * (log (t/x) - log (2*π))/(2*π)) =
    (∫ t in Ioi (0:ℝ), kernel t * log t)/(2*π) +
    (log (1/x)-log (2*π))/4 := by
  let c := log (1/x)-log (2*π)
  have e : EqOn (fun t => kernel t * (log (t/x)-log (2*π))/(2*π))
      (fun t => (kernel t * log t + kernel t * c)/(2*π)) (Ioi (0:ℝ)) := by
    intro t ht
    have p : 0 < t := ht
    dsimp only [c]
    rw [log_div p.ne' hx.ne',log_div one_ne_zero hx.ne',log_one]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi e,integral_div,
    integral_add h (integrable.integrableOn.mul_const c),integral_mul_const,mass]
  unfold c
  field_simp
  ring

#print axioms shift
#print axioms half
#print axioms integrable
#print axioms mass
end
end NativeSlotMoment
