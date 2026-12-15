import NativeTransferSecond
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace NativeTransferJet
open NativeTransferSparse NativeTransferRoot NativeTransferBounds NativeTransferClear
open NativeTransferBox NativeTransferDiff NativeTransferPerron NativeTransferBudget
open NativeTransferRayleigh NativeTransferLambda NativeTransferFive NativeTransferFirst
open Metric Finset NativeTransferSecond
open scoped Topology
noncomputable section

def six (u v w x : ℝ) := (u+2*v)^2 + (u+2*w)^2 + (u+2*x)^2 +
  (v+2*w)^2 + (v+2*x)^2 + (w+2*x)^2
def four (u v w x : ℝ) := (u+2)^2 + (v+2)^2 + (w+2)^2 + (x+2)^2

def A (z : E) := z 3 * six (z 4) (z 5) (z 6) 1
def B5 (z : E) := six (z 7) (z 8) (z 9) (z 10)
def C5 (z : E) := four (z 7) (z 8) (z 9) (z 10)
def ca (i : I) := if i.val = 9 then (-1 : ℝ) else Real.sqrt 3
def cb (i : I) := if i.val = 9 then Real.sqrt 3 else (-1 : ℝ)

def polynomial (z : E) (i : I) :=
  ca i * A z * (b z)^2 * (c z)^2 + cb i * B5 z * (a z)^2 * (c z)^2 -
  C5 z * (a z)^2 * (b z)^2

set_option maxHeartbeats 12000000 in
theorem expand (z : E) (i : I) (hi : 9 ≤ i.val)
    (pa : a z ≠ 0) (pb : b z ≠ 0) (pc : c z ≠ 0) :
    cleared z i = polynomial z i := by
  have wb (k : Fin 16) : w z k =
      if k.val < 6 then a z else if (triple k).2.1 = 4 then c z else b z := by
    fin_cases k <;> norm_num [w,budget,NativeTransferBudget.slope,triple,a,b,c] <;> ring
  unfold w at wb
  have ea : 1+z 0-Real.sqrt 3*z 1 = a z := rfl
  have eb : Real.sqrt 3*z 0-z 1-1 = -(b z) := by unfold b; ring
  have ec : 1+z 0+z 1 = c z := rfl
  have h : i = 9 ∨ i = 10 := by
    rw [Fin.ext_iff,Fin.ext_iff]
    change i.val = 9 ∨ i.val = 10
    omega
  rcases h with rfl | rfl <;> (
    norm_num [cleared,NativeTransferSystem.residual,denominator,grad,coeff,edge,wb,
      NativeTransferBudget.slope,triple,Fin.sum_univ_succ,vec4,vec5,ea,eb,ec,
      polynomial,ca,cb,A,B5,C5,six,four]
    field_simp
    all_goals ring)

theorem alongPoly (z : E) (hz : z ∈ closedBall center radius) (i j : I) (hi : 9 ≤ i.val) :
    HasDerivAt (fun t => polynomial (shift z j t) i) (jac z i j) 0 := by
  obtain ⟨ha,h,hc⟩ := scales z hz
  have pa : 0 < a z := by unfold a; linarith
  have pc : 0 < c z := by unfold c; linarith
  have pb : 0 < b z := by
    by_contra! e
    have t := mul_nonpos_of_nonneg_of_nonpos pc.le e
    unfold b c at t
    linarith
  have ca' : ContinuousAt (fun t : ℝ => a (shift z j t)) 0 := by unfold a shift; fun_prop
  have cb' : ContinuousAt (fun t : ℝ => b (shift z j t)) 0 := by unfold b shift; fun_prop
  have cc' : ContinuousAt (fun t : ℝ => c (shift z j t)) 0 := by unfold c shift; fun_prop
  have e : shift z j 0 = z := by simp [shift]
  apply (along z hz i j).congr_of_eventuallyEq
  filter_upwards [ca'.eventually_ne (by rw [e]; exact pa.ne'),
    cb'.eventually_ne (by rw [e]; exact pb.ne'),cc'.eventually_ne (by rw [e]; exact pc.ne')]
    with t u v w
  exact (expand _ i hi u v w).symm

def g (z : E) (j : I) :=
  if j.val = 3 then six (z 4) (z 5) (z 6) 1 else
  z 3 * (4 * (z 4+z 5+z 6+1) + (2+6*((j.val-4:ℕ):ℝ))*z j)
def h5 (z : E) (j : I) := 4*total z + (2+6*((j.val-7:ℕ):ℝ))*z j
def slopeV (z : E) (i j : I) :=
  if j.val < 7 then ca i * g z j * (b z)^2 * (c z)^2
  else cb i * h5 z j * (a z)^2 * (c z)^2 - 2*(z j+2)*(a z)^2*(b z)^2

set_option maxHeartbeats 8000000 in
theorem vector (z : E) (hz : z ∈ closedBall center radius) (i j : I)
    (hi : 9 ≤ i.val) (hj : 3 ≤ j.val) : jac z i j = slopeV z i j := by
  have e (t : ℝ) (k : I) (hk : k.val < 3) : shift z j t k = z k := by
    simp [shift,axis,show k ≠ j by intro he; rw [he] at hk; omega]
  have ea (t : ℝ) : a (shift z j t) = a z := by simp only [a,e t 0 (by decide),e t 1 (by decide)]
  have eb (t : ℝ) : b (shift z j t) = b z := by simp only [b,e t 0 (by decide),e t 1 (by decide)]
  have ec (t : ℝ) : c (shift z j t) = c z := by simp only [c,e t 0 (by decide),e t 1 (by decide)]
  let q := fun t : ℝ => polynomial (shift z j t) i
  have f (t : ℝ) : q t = q 0 + t * slopeV z i j + t^2 * (q 1 - q 0 - slopeV z i j) := by
    simp only [q,polynomial,ea,eb,ec]
    fin_cases j <;> norm_num at hj <;>
      norm_num [slopeV,g,h5,total,A,B5,C5,six,four,shift,axis] <;> ring
  apply (alongPoly z hz i j hi).unique
  have d := (((hasDerivAt_id' (0:ℝ)).mul_const (slopeV z i j)).const_add (q 0)).add
    (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (q 1 - q 0 - slopeV z i j))
  have eq : q = fun t => q 0 + t * slopeV z i j + t^2 * (q 1 - q 0 - slopeV z i j) := funext f
  change HasDerivAt q _ _
  exact (show HasDerivAt _ _ _ from (by simpa using! d : HasDerivAt
    (fun t => q 0 + t * slopeV z i j + t^2 * (q 1 - q 0 - slopeV z i j))
      (slopeV z i j) 0)).congr_of_eventuallyEq (Filter.EventuallyEq.of_eq eq)

def slopeP (z : E) (i j : I) :=
  ca i * A z * (2*b z*db j * c z^2 + b z^2 * (2*c z)) +
  cb i * B5 z * (2*a z*slopeA j*c z^2 + a z^2*(2*c z)) -
  C5 z * (2*a z*slopeA j*b z^2 + a z^2*(2*b z*db j))

theorem param (z : E) (hz : z ∈ closedBall center radius) (i j : I)
    (hi : 9 ≤ i.val) (hj : j.val < 2) : jac z i j = slopeP z i j := by
  have da : HasDerivAt (fun t => a (shift z j t)) (slopeA j) 0 := by
    have e : (fun t => a (shift z j t)) = fun t => a z + t * slopeA j := by
      funext t; simp [a,shift,slopeA]; ring
    rw [e]
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (slopeA j)).const_add (a z)
  have db' : HasDerivAt (fun t => b (shift z j t)) (db j) 0 := by
    have e : (fun t => b (shift z j t)) = fun t => b z + t * db j := by
      funext t; simp [b,shift,db]; ring
    rw [e]
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (db j)).const_add (b z)
  have dc : HasDerivAt (fun t => c (shift z j t)) 1 0 := by
    have e : (fun t => c (shift z j t)) = fun t => c z + t := by
      funext t
      have h : j = 0 ∨ j = 1 := by
        rw [Fin.ext_iff,Fin.ext_iff]; change j.val = 0 ∨ j.val = 1; omega
      rcases h with rfl | rfl <;> norm_num [c,shift,axis] <;> ring
    rw [e]
    exact (hasDerivAt_id' (0:ℝ)).const_add (c z)
  have d := (((((db'.pow 2).mul (dc.pow 2)).const_mul (ca i * A z)).add
    (((da.pow 2).mul (dc.pow 2)).const_mul (cb i * B5 z))).sub
    (((da.pow 2).mul (db'.pow 2)).const_mul (C5 z)))
  have e (t : ℝ) (k : I) (hk : 2 ≤ k.val) : shift z j t k = z k := by
    simp [shift,axis,show k ≠ j by intro he; rw [he] at hk; omega]
  have q := alongPoly z hz i j hi
  simp only [polynomial,A,B5,C5,e _ 3 (by decide),e _ 4 (by decide),e _ 5 (by decide),
    e _ 6 (by decide),e _ 7 (by decide),e _ 8 (by decide),e _ 9 (by decide),e _ 10 (by decide),
    mul_assoc] at q
  simp only [Pi.sub_def,Pi.add_def,Pi.mul_apply,Pi.pow_apply,A,B5,C5,mul_assoc] at d
  have t := q.unique d
  rw [t]
  simp [slopeP,A,B5,C5,show shift z j 0 = z by simp [shift]]
  ring

#print axioms param
#print axioms vector
#print axioms alongPoly
#print axioms expand
end
end NativeTransferJet
