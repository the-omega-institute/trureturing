import NativeTransferFive
namespace NativeTransferFirst
open NativeTransferSparse NativeTransferRoot NativeTransferBounds NativeTransferClear
open NativeTransferBox NativeTransferDiff NativeTransferPerron NativeTransferBudget
open NativeTransferSystem Metric Finset NativeTransferLambda
open scoped Topology
noncomputable section

def a (z : E) := 1 + z 0 - Real.sqrt 3 * z 1
def base (z : E) (i : I) := (∑ k ∈ range 4, vec4 z k) - z 2 * vec4 z i.val
def rest (z : E) (i : I) := ∑ k : Fin 16, if k.val < 6 then
  line (vec4 z) k * line (NativeTransferSystem.unit i.val) k else 0

theorem split4 (z : E) (i : I) (hi : i.val < 4) (ha : a z ≠ 0) :
    cleared z i = a z * base z i + rest z i := by
  have u : ∑ k ∈ range 4, NativeTransferSystem.unit i.val k = 1 := by
    simp [NativeTransferSystem.unit,hi]
  have v (k : Fin 16) (hk : k.val < 6) : w z k = a z := by
    fin_cases k <;> norm_num at hk <;> norm_num [w,budget,NativeTransferBudget.slope,triple,a] <;> ring
  have e (k : Fin 16) :
      (if k.val < 6 then line (vec4 z) k * line (NativeTransferSystem.unit i.val) k / w z k else 0) =
      (if k.val < 6 then line (vec4 z) k * line (NativeTransferSystem.unit i.val) k else 0) / a z := by
    split
    · rw [v k (by assumption)]
    · simp
  simp only [cleared,denominator,NativeTransferSystem.residual,hi,ite_true,form,u,mul_one]
  unfold w at e
  simp_rw [e]
  simp only [div_eq_mul_inv,← sum_mul]
  unfold base rest
  unfold a at ha ⊢
  generalize 1 + z 0 - Real.sqrt 3 * z 1 = q at ha ⊢
  field_simp
  ring

def slopeA (j : I) := axis j 0 - Real.sqrt 3 * axis j 1

theorem diff (z : E) (hz : z ∈ closedBall center radius) (i j : I)
    (hi : i.val < 4) (hj : j.val < 2) : jac z i j = slopeA j * base z i := by
  have eq (t : ℝ) : a (shift z j t) = a z + t * slopeA j := by
    simp [shift,a,slopeA]; ring
  have pos : 0 < a z := by unfold a; linarith [(scales z hz).1]
  have cont : ContinuousAt (fun t : ℝ => a z + t * slopeA j) 0 := by fun_prop
  have h := cont.eventually_ne (show a z + (0:ℝ)*slopeA j ≠ 0 by simpa using pos.ne')
  apply (along z hz i j).unique
  have d : HasDerivAt (fun t : ℝ => (a z + t*slopeA j)*base z i + rest z i)
      (slopeA j * base z i) 0 := by
    simpa using ((((hasDerivAt_id' (0:ℝ)).mul_const (slopeA j)).const_add (a z)).mul_const
      (base z i)).add_const (rest z i)
  apply d.congr_of_eventuallyEq
  filter_upwards [h] with t ht
  have e (k : I) (hk : 2 ≤ k.val) : shift z j t k = z k := by
    simp [shift,axis,show k ≠ j by intro ht; rw [ht] at hk; omega]
  have v : vec4 (shift z j t) = vec4 z := by
    funext n
    unfold vec4
    split
    · exact e ⟨4+n,by omega⟩ (by simp; omega)
    · rfl
  rw [split4 _ i hi (by rw [eq]; exact ht),eq]
  simp only [base,rest,e 2 (by decide),v]

theorem coords (z : E) (hz : z ∈ closedBall center radius) :
    (0.460515076 ≤ z 4 ∧ z 4 ≤ 0.460515077) ∧
    (0.561486187 ≤ z 5 ∧ z 5 ≤ 0.561486188) ∧
    (0.719168945 ≤ z 6 ∧ z 6 ≤ 0.719168946) := by
  have h (i : I) := (norm_le_pi_norm (z-center) i).trans
    (show ‖z-center‖ ≤ radius by rw [← dist_eq_norm]; exact hz)
  have x := h 4
  have y := h 5
  have u := h 6
  norm_num [Pi.sub_apply,Real.norm_eq_abs,abs_le,center,radius] at x y u
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

set_option maxHeartbeats 3000000 in
theorem bounds (z : E) (hz : z ∈ closedBall center radius) (i : Fin 4) (j : Fin 2) :
    |jac z ⟨i.val,by omega⟩ ⟨j.val,by omega⟩ -
      J ⟨i.val,by omega⟩ ⟨j.val,by omega⟩| ≤ 1/5000 := by
  rw [diff z hz _ _ i.isLt j.isLt]
  obtain ⟨x,y,u⟩ := coords z hz
  have l := (NativeTransferFive.tight z hz).2.2
  have s : 1.732050807 ≤ Real.sqrt 3 ∧ Real.sqrt 3 ≤ 1.732050808 := by
    constructor <;> linarith [NativeTransferCenter.sqrt_bounds]
  fin_cases i
  · have p := prod _ _ _ _ _ _ (by norm_num) (by norm_num) l x
    have h : 7403912/1000000 ≤ -base z 0 ∧ -base z 0 ≤ 7403915/1000000 := by
      norm_num [base,vec4,sum_range_succ]
      constructor <;> linarith
    have t := prod _ _ _ _ _ _ (by norm_num) (by norm_num) s h
    fin_cases j <;> norm_num [slopeA,axis,J,V,abs_le] <;>
      constructor <;> linarith only [h,t]
  · have p := prod _ _ _ _ _ _ (by norm_num) (by norm_num) l y
    have h : 9628292/1000000 ≤ -base z 1 ∧ -base z 1 ≤ 9628295/1000000 := by
      norm_num [base,vec4,sum_range_succ]
      constructor <;> linarith
    have t := prod _ _ _ _ _ _ (by norm_num) (by norm_num) s h
    fin_cases j <;> norm_num [slopeA,axis,J,V,abs_le] <;>
      constructor <;> linarith only [h,t]
  · have p := prod _ _ _ _ _ _ (by norm_num) (by norm_num) l u
    have h : 13102021/1000000 ≤ -base z 2 ∧ -base z 2 ≤ 13102024/1000000 := by
      norm_num [base,vec4,sum_range_succ]
      constructor <;> linarith
    have t := prod _ _ _ _ _ _ (by norm_num) (by norm_num) s h
    fin_cases j <;> norm_num [slopeA,axis,J,V,abs_le] <;>
      constructor <;> linarith only [h,t]
  · have h : 19288691/1000000 ≤ -base z 3 ∧ -base z 3 ≤ 19288694/1000000 := by
      norm_num [base,vec4,sum_range_succ]
      constructor <;> linarith
    have t := prod _ _ _ _ _ _ (by norm_num) (by norm_num) s h
    fin_cases j <;> norm_num [slopeA,axis,J,V,abs_le] <;>
      constructor <;> linarith only [h,t]

theorem count :
    (Finset.univ.filter (fun p : I × I => 4 ≤ p.1.val ∧
      (p.2.val < 2 ∨ 9 ≤ p.1.val) ∧ p.2 ≠ 2 ∧ V p.1 p.2 ≠ 0)).card = 30 := by
  decide +kernel

theorem remaining (near : ∀ z ∈ closedBall center radius, ∀ i j : I,
    4 ≤ i.val → (j.val < 2 ∨ 9 ≤ i.val) → j ≠ 2 → V i j ≠ 0 →
      |jac z i j - J i j| ≤ 1/5000) :
    ∃! z, z ∈ closedBall center radius ∧ NativeTransferSystem.residual z = 0 ∧ optimal z := by
  apply NativeTransferFive.remaining
  intro z hz i j h e t
  by_cases hi : 4 ≤ i.val
  · exact near z hz i j hi t e h
  exact bounds z hz ⟨i.val,by omega⟩ ⟨j.val,by omega⟩

#print axioms count
#print axioms remaining
#print axioms bounds
#print axioms diff
end
end NativeTransferFirst
