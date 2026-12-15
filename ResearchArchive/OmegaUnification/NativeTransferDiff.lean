import NativeTransferBridge
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow

namespace NativeTransferDiff
open NativeTransferRoot NativeTransferBounds NativeTransferClear NativeTransferBox Metric Finset
open NativeTransferBridge NativeTransferBudget NativeTransferPerron NativeTransferSystem
open NativeTransferRayleigh NativeTransferInactive
noncomputable section

def w (z : E) := budget (Real.sqrt 3) 0 (z 0) (z 1)

theorem nz (z : E) (hz : z ∈ closedBall center radius) (i : Fin 16) : w z i ≠ 0 := by
  have h := enclosed z hz 0
  have k := enclosed z hz 1
  norm_num [NativeTransferEndpoints.box,digits] at h k
  exact ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ) < 13/20)
    (positive (z 0) (z 1) (by linarith) (by linarith) (by linarith) i))

theorem df (z : E) (hz : z ∈ closedBall center radius) :
    DifferentiableAt ℝ cleared z := by
  have dw (i : Fin 16) : DifferentiableAt ℝ (fun y => w y i) z := by
    unfold w budget
    fun_prop
  have d4 (i : ℕ) : DifferentiableAt ℝ (fun y => vec4 y i) z := by
    unfold vec4
    by_cases h : i < 3 <;> simp only [h, ↓reduceDIte] <;> fun_prop
  have d5 (i : ℕ) : DifferentiableAt ℝ (fun y => vec5 y i) z := by
    unfold vec5
    by_cases h : i < 4 <;> simp only [h, ↓reduceDIte] <;> fun_prop
  have fm (m : ℕ) (p : Fin 16 → Prop) [DecidablePred p] (v : E → ℕ → ℝ)
      (dv : ∀ i, DifferentiableAt ℝ (fun y => v y i) z) (u : ℕ → ℝ) :
      DifferentiableAt ℝ (fun y => form m p (w y) (v y) u) z := by
    unfold form
    apply DifferentiableAt.add
    · exact (DifferentiableAt.fun_sum fun i _ => dv i).mul (differentiableAt_const _)
    apply DifferentiableAt.fun_sum
    intro i _
    by_cases h : p i
    · simp only [h,ite_true]
      simp only [div_eq_mul_inv]
      refine DifferentiableAt.mul ?_ ((dw i).inv (nz z hz i))
      unfold line
      fun_prop
    · simp only [h,ite_false]
      fun_prop
  apply differentiableAt_pi.mpr
  intro i
  unfold cleared
  apply DifferentiableAt.mul
  · simp only [denominator]
    split_ifs <;> fun_prop
  simp only [NativeTransferSystem.residual]
  split_ifs
  · exact (fm _ _ _ d4 _).sub ((differentiableAt_apply _ _).mul (d4 _))
  · exact (fm _ _ _ d5 _).sub ((differentiableAt_apply _ _).mul (d5 _))
  · unfold grad
    apply DifferentiableAt.fun_sum
    intro k _
    apply DifferentiableAt.mul _ (differentiableAt_const _)
    simp only [div_eq_mul_inv]
    refine DifferentiableAt.mul ?_ (((dw k).pow 2).inv (pow_ne_zero 2 (nz z hz k)))
    unfold coeff edge
    split_ifs <;> fun_prop

def axis (j : I) : E := fun i => if i = j then 1 else 0

def jac (z : E) (i j : I) : ℝ := fderiv ℝ cleared z (axis j) i

theorem derivative (z : E) (hz : z ∈ closedBall center radius) :
    HasFDerivAt cleared (op (jac z)) z := by
  have e : op (jac z) = fderiv ℝ cleared z := by
    ext x i
    rw [eval]
    have hx : (∑ j, x j • axis j) = x := by
      funext k
      simp [axis,Finset.sum_apply]
    calc
      _ = fderiv ℝ cleared z (∑ j, x j • axis j) i := by
        simp [jac,map_sum,Finset.sum_apply,mul_comm]
      _ = _ := by rw [hx]
  rw [e]
  exact (df z hz).hasFDerivAt

theorem reduce (small : ∀ i, |cleared center i| ≤ radius/8)
    (near : ∀ z ∈ closedBall center radius, ∀ i j, |jac z i j - J i j| ≤ 1/5000) :
    ∃! z, z ∈ closedBall center radius ∧ NativeTransferSystem.residual z = 0 ∧ optimal z :=
  certify jac small derivative near

#print axioms reduce
#print axioms df
end
end NativeTransferDiff
