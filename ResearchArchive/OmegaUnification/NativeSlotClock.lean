import NativeSlotFiber
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
namespace NativeSlotClock
open Real NativeSlotFiber
noncomputable section

def progress (s : ℝ) := sin s ^ 2
def base (s : ℝ) := (cos (2*s), (0:ℝ), -sin (2*s))

theorem correspondence (s : ℝ) (h : s ∈ Set.Icc (0:ℝ) (π/2)) :
    arc (progress s) = base s := by
  have a := sin_nonneg_of_nonneg_of_le_pi h.1 (by linarith [h.2,pi_pos])
  have b := cos_nonneg_of_mem_Icc (show s ∈ Set.Icc (-(π/2)) (π/2) from
    ⟨by linarith [h.1,pi_pos],h.2⟩)
  have e : 1-sin s^2 = cos s^2 := by linarith [sin_sq_add_cos_sq s]
  simp only [arc,progress,base,Prod.mk.injEq]
  constructor
  · rw [cos_two_mul]; linarith [sin_sq_add_cos_sq s]
  · rw [e,sqrt_sq b,sqrt_sq a,sin_two_mul]
    exact ⟨trivial,by ring⟩

theorem unique (s t : ℝ) (h : s ∈ Set.Icc (0:ℝ) (π/2)) :
    arc t = base s ↔ t = progress s := by
  rw [← correspondence s h]
  refine ⟨fun e => ?_,fun e => by rw [e]⟩
  have a : 1-2*t = 1-2*progress s := congrArg Prod.fst e
  linarith

theorem rate (s : ℝ) : HasDerivAt progress (sin (2*s)) s := by
  unfold progress
  convert (Real.hasDerivAt_sin s).pow 2 using 1
  rw [sin_two_mul]
  norm_num

theorem speeds (s : ℝ) :
    (deriv Real.cos s)^2 + (deriv Real.sin s)^2 = 1 ∧
    (deriv (fun u => (base u).1) s)^2 + (deriv (fun u => (base u).2.2) s)^2 = 4 := by
  have a := (hasDerivAt_id' s).const_mul (2:ℝ)
  constructor
  · rw [(Real.hasDerivAt_cos s).deriv,(Real.hasDerivAt_sin s).deriv,neg_sq,sin_sq_add_cos_sq]
  · unfold base
    have h : HasDerivAt (fun u => -sin (2*u)) (-(cos (2*s)*(2*1))) s := a.sin.neg
    rw [a.cos.deriv,h.deriv]
    nlinarith [sin_sq_add_cos_sq (2*s)]

theorem endpoints : deriv progress 0 = 0 ∧ deriv progress (π/2) = 0 ∧
    deriv progress (π/4) = 1 := by
  simp only [(rate _).deriv]
  rw [show 2*(π/2) = π by ring,show 2*(π/4) = π/2 by ring]
  simp

#print axioms correspondence
#print axioms unique
#print axioms rate
#print axioms speeds
#print axioms endpoints
end
end NativeSlotClock
