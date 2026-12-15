import NativeTransferBox
namespace NativeTransferSystem
open NativeTransferRoot NativeTransferBox NativeTransferBudget NativeTransferRayleigh
open NativeTransferPerron Finset
noncomputable section

def unit (i j : ℕ) : ℝ := if i = j then 1 else 0

theorem rows (m : ℕ) (p : Fin 16 → Prop) [DecidablePred p]
    (valid : ∀ i, p i → (triple i).1 < m ∧ (triple i).2.1 < m)
    (x : Fin 16 → ℝ) (v : ℕ → ℝ) (L : ℝ)
    (h : ∀ j < m, form m p x v (unit j) = L*v j) (u : ℕ → ℝ) :
    form m p x v u = L * ∑ i ∈ range m, v i*u i := by
  have lin (i : Fin 16) :
      (∑ j ∈ range m, (if p i then line v i * line (unit j) i / x i else 0)*u j) =
      if p i then line v i * line u i / x i else 0 := by
    by_cases hi : p i
    · obtain ⟨a,b⟩ := valid i hi
      have r : ∑ j ∈ range m, line (unit j) i * u j = line u i := by
        simp only [line,unit,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
        simp [ite_mul,a,b]
      simp only [hi,ite_true]
      have t (j : ℕ) : line v i * line (unit j) i / x i * u j =
          line v i / x i * (line (unit j) i * u j) := by ring
      simp only [t,← mul_sum,r]
      ring
    · simp [hi]
  have t : (∑ j ∈ range m, form m p x v (unit j) * u j) =
      L * ∑ i ∈ range m, v i*u i := by
    rw [mul_sum]
    exact sum_congr rfl fun j hj => by rw [h j (mem_range.mp hj),mul_assoc]
  rw [← t]
  unfold form
  simp only [add_mul,sum_add_distrib]
  congr 1
  · rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    simp [unit,mem_range.mp hj]
  · simp only [sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => (lin i).symm

open Metric NativeTransferInactive

def residual (z : E) (i : Fin 11) :=
  let x := budget (Real.sqrt 3) 0 (z 0) (z 1)
  if i.val < 4 then
    form 4 (fun k => k.val < 6) x (vec4 z) (unit i.val) - z 2 * vec4 z i.val
  else if i.val < 9 then
    form 5 (fun k => ¬ k.val < 6) x (vec5 z) (unit (i.val-4)) - z 2 * vec5 z (i.val-4)
  else grad (Real.sqrt 3) (coeff (z 3) (vec4 z) (vec5 z)) x (i.val-5)

theorem conclude (z : E) (hz : z ∈ closedBall center radius) (h : residual z = 0) :
    let x := budget (Real.sqrt 3) 0 (z 0) (z 1)
    (∀ m ≤ 3, ∀ y : ℕ → ℝ, 0 < ∑ i ∈ range m, y i^2 →
      block m (1-Real.sqrt 3*((z 0)+(z 1))) y < (z 2) * ∑ i ∈ range m, y i^2) ∧
    left x (vec4 z) = (z 2) * ∑ i ∈ range 4, (vec4 z) i^2 ∧
    right x (vec5 z) = (z 2) * ∑ i ∈ range 5, (vec5 z) i^2 ∧
    (∀ y, left x y ≤ (z 2) * ∑ i ∈ range 4, y i^2) ∧
    (∀ y, right x y ≤ (z 2) * ∑ i ∈ range 5, y i^2) ∧
    (∀ (u : Fin 4 → ℝ) (A B : ℝ), (∀ j, 0 ≤ u j) →
      (∀ i, 0 < budget (Real.sqrt 3) u A B i) →
      (∀ y, left (budget (Real.sqrt 3) u A B) y ≤ (z 2) * ∑ i ∈ range 4, y i^2) →
      (∀ y, right (budget (Real.sqrt 3) u A B) y ≤ (z 2) * ∑ i ∈ range 5, y i^2) →
      (∀ j, u j = 0) ∧ A = (z 0) ∧ B = (z 1)) := by
  apply verified z hz
  · exact congrFun h 9
  · exact congrFun h 10
  · apply rows
    · decide
    · intro j hj
      have t := congrFun h ⟨j,by omega⟩
      simp only [residual,hj,ite_true,Pi.zero_apply] at t
      exact sub_eq_zero.mp t
  · apply rows
    · decide
    · intro j hj
      have t := congrFun h ⟨j+4,by omega⟩
      simp only [residual,show ¬ j+4 < 4 by omega,show j+4 < 9 by omega,
        ite_false,ite_true,Nat.add_sub_cancel,Pi.zero_apply] at t
      exact sub_eq_zero.mp t

#print axioms conclude
#print axioms rows
end
end NativeTransferSystem
