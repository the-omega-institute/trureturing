import NativeTransferCenter
namespace NativeTransferStationary
open NativeTransferCenter NativeTransferRoot NativeTransferClear NativeTransferBox
open NativeTransferBudget NativeTransferRayleigh Finset
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 6000

theorem last9 : |cleared center 9| ≤ radius/8 := by
  norm_num [cleared,denominator,NativeTransferSystem.residual,grad,coeff,edge,
    budget,NativeTransferBudget.slope,triple,vec4,vec5,center,radius,Fin.sum_univ_succ]
  have ha : 0 < 5265827178719375107933507242074887852082976581 / 5000000000000000000000000000000000000000000000 +
      -(Real.sqrt 3 * (144627026831941877399442852885892139289452803 / 1000000000000000000000000000000000000000000000)) := by linarith [sqrt_bounds.2]
  have hb : 0 < 1 + -(Real.sqrt 3 * (265827178719375107933507242074887852082976581 / 5000000000000000000000000000000000000000000000)) +
        144627026831941877399442852885892139289452803 / 1000000000000000000000000000000000000000000000 := by linarith [sqrt_bounds.2]
  set a := 5265827178719375107933507242074887852082976581 / 5000000000000000000000000000000000000000000000 +
      -(Real.sqrt 3 * (144627026831941877399442852885892139289452803 / 1000000000000000000000000000000000000000000000))
  set b := 1 + -(Real.sqrt 3 * (265827178719375107933507242074887852082976581 / 5000000000000000000000000000000000000000000000)) +
        144627026831941877399442852885892139289452803 / 1000000000000000000000000000000000000000000000
  have move (x y : ℝ) (hx : 0 ≤ x) : x * |y| = |x*y| := by rw [abs_mul,abs_of_nonneg hx]
  rw [move _ _ (by positivity),abs_le]
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  constructor <;> field_simp <;> subst a <;> subst b <;>
    linarith only [sqrt_bounds.1,sqrt_bounds.2,sq,congrArg (fun t : ℝ => t * Real.sqrt 3 ^ 1) sq,
      congrArg (fun t : ℝ => t * Real.sqrt 3 ^ 2) sq,
      congrArg (fun t : ℝ => t * Real.sqrt 3 ^ 3) sq,
      congrArg (fun t : ℝ => t * Real.sqrt 3 ^ 4) sq,
      congrArg (fun t : ℝ => t * Real.sqrt 3 ^ 5) sq,
      congrArg (fun t : ℝ => t * Real.sqrt 3 ^ 6) sq,
      congrArg (fun t : ℝ => t * Real.sqrt 3 ^ 7) sq]

theorem last10 : |cleared center 10| ≤ radius/8 := by
  norm_num [cleared,denominator,NativeTransferSystem.residual,grad,coeff,edge,
    budget,NativeTransferBudget.slope,triple,vec4,vec5,center,radius,Fin.sum_univ_succ]
  have ha : 0 < 5265827178719375107933507242074887852082976581 / 5000000000000000000000000000000000000000000000 +
      -(Real.sqrt 3 * (144627026831941877399442852885892139289452803 / 1000000000000000000000000000000000000000000000)) := by linarith [sqrt_bounds.2]
  have hb : 0 < 1 + -(Real.sqrt 3 * (265827178719375107933507242074887852082976581 / 5000000000000000000000000000000000000000000000)) +
        144627026831941877399442852885892139289452803 / 1000000000000000000000000000000000000000000000 := by linarith [sqrt_bounds.2]
  set a := 5265827178719375107933507242074887852082976581 / 5000000000000000000000000000000000000000000000 +
      -(Real.sqrt 3 * (144627026831941877399442852885892139289452803 / 1000000000000000000000000000000000000000000000))
  set b := 1 + -(Real.sqrt 3 * (265827178719375107933507242074887852082976581 / 5000000000000000000000000000000000000000000000)) +
        144627026831941877399442852885892139289452803 / 1000000000000000000000000000000000000000000000
  have move (x y : ℝ) (hx : 0 ≤ x) : x * |y| = |x*y| := by rw [abs_mul,abs_of_nonneg hx]
  rw [move _ _ (by positivity),abs_le]
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  constructor <;> field_simp <;> subst a <;> subst b <;>
    linarith only [sqrt_bounds.1,sqrt_bounds.2,sq,congrArg (fun t : ℝ => t * Real.sqrt 3 ^ 1) sq,
      congrArg (fun t : ℝ => t * Real.sqrt 3 ^ 2) sq,
      congrArg (fun t : ℝ => t * Real.sqrt 3 ^ 3) sq,
      congrArg (fun t : ℝ => t * Real.sqrt 3 ^ 4) sq,
      congrArg (fun t : ℝ => t * Real.sqrt 3 ^ 5) sq,
      congrArg (fun t : ℝ => t * Real.sqrt 3 ^ 6) sq,
      congrArg (fun t : ℝ => t * Real.sqrt 3 ^ 7) sq]

theorem small (i : Fin 11) : |cleared center i| ≤ radius/8 := by
  fin_cases i
  · exact NativeTransferCenter.first 0
  · exact NativeTransferCenter.first 1
  · exact NativeTransferCenter.first 2
  · exact NativeTransferCenter.first 3
  · exact NativeTransferCenter.second 0
  · exact NativeTransferCenter.second 1
  · exact NativeTransferCenter.second 2
  · exact NativeTransferCenter.second 3
  · exact ninth
  · exact last9
  · exact last10

open Metric NativeTransferDiff NativeTransferBounds
theorem finish (near : ∀ z ∈ closedBall center radius, ∀ i j, |jac z i j - J i j| ≤ 1/5000) :
    ∃! z, z ∈ closedBall center radius ∧ NativeTransferSystem.residual z = 0 ∧ optimal z :=
  NativeTransferDiff.reduce small near

#print axioms small
#print axioms finish
end
end NativeTransferStationary
