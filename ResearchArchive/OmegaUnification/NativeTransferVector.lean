import NativeTransferLambda
namespace NativeTransferVector
open NativeTransferSparse NativeTransferRoot NativeTransferBounds NativeTransferClear
open NativeTransferBox NativeTransferDiff NativeTransferPerron NativeTransferBudget
open NativeTransferSystem Metric Finset
noncomputable section

theorem affine (m : ℕ) (p : Fin 16 → Prop) [DecidablePred p] (x : Fin 16 → ℝ)
    (u v y : ℕ → ℝ) (t : ℝ) :
    form m p x (fun k => u k + t * v k) y = form m p x u y + t * form m p x v y := by
  unfold form
  rw [sum_add_distrib,← mul_sum,add_mul,mul_add t,← add_assoc, mul_assoc t]
  have e (i : Fin 16) :
      (if p i then line (fun k => u k + t * v k) i * line y i / x i else 0) =
      (if p i then line u i * line y i / x i else 0) +
      t * (if p i then line v i * line y i / x i else 0) := by
    split
    · unfold line; ring
    · ring
  simp_rw [e]
  rw [sum_add_distrib,← mul_sum]
  ring

theorem move4 (z : E) (j : Fin 3) (t : ℝ) :
    vec4 (shift z ⟨4+j.val,by omega⟩ t) =
      fun k => vec4 z k + t * NativeTransferSystem.unit j.val k := by
  funext k
  unfold vec4 NativeTransferSystem.unit
  by_cases h : k < 3
  · simp [h,shift,axis,Fin.ext_iff,eq_comm]
  · simp [h,show j.val ≠ k by omega]

def entry4 (z : E) (i : Fin 4) (j : Fin 3) :=
  form 4 (fun k => k.val < 6) (w z) (NativeTransferSystem.unit j.val)
    (NativeTransferSystem.unit i.val) - z 2 * NativeTransferSystem.unit j.val i.val

theorem diff4 (z : E) (hz : z ∈ closedBall center radius) (i : Fin 4) (j : Fin 3) :
    jac z ⟨i.val,by omega⟩ ⟨4+j.val,by omega⟩ =
      (1 + z 0 - Real.sqrt 3*z 1) * entry4 z i j := by
  let r : I := ⟨i.val,by omega⟩
  let c : I := ⟨4+j.val,by omega⟩
  have f (t : ℝ) : cleared (shift z c t) r =
      cleared z r + t * ((1 + z 0 - Real.sqrt 3*z 1) * entry4 z i j) := by
    have eq (k : I) (hk : k.val < 4) : shift z c t k = z k := by
      have h : k ≠ c := by unfold c; intro e; rw [e] at hk; simp at hk
      simp [shift,axis,h]
    have a : r.val < 4 := i.isLt
    have b : vec4 (shift z c t) = _ := move4 z j t
    simp only [cleared,denominator,NativeTransferSystem.residual,a,ite_true,eq 0 (by decide),
      eq 1 (by decide),eq 2 (by decide),b,affine,entry4,w,r]
    ring
  have d := along z hz r c
  simp only [f] at d
  apply d.unique
  simpa using ((hasDerivAt_id' (0:ℝ)).mul_const ((1 + z 0 - Real.sqrt 3*z 1) * entry4 z i j)).const_add
    (cleared z r)

open NativeTransferLambda NativeTransferEndpoints

set_option maxHeartbeats 5000000 in
theorem block4 (z : E) (hz : z ∈ closedBall center radius) (i : Fin 4) (j : Fin 3) :
    |jac z ⟨i.val,by omega⟩ ⟨4+j.val,by omega⟩ -
      J ⟨i.val,by omega⟩ ⟨4+j.val,by omega⟩| ≤ 1/5000 := by
  rw [diff4 z hz i j]
  have a := (scales z hz).1
  have l := enclosed z hz 2
  norm_num [box,digits] at l
  have p := prod _ _ _ _ _ _ (by norm_num) (by norm_num) a l
  have h : 0 < 1+z 0-Real.sqrt 3*z 1 := by linarith
  have wa (k : Fin 16) (hk : k.val < 6) : w z k = 1+z 0-Real.sqrt 3*z 1 := by
    fin_cases k <;> norm_num at hk <;> norm_num [w,budget,NativeTransferBudget.slope,triple] <;> ring
  fin_cases i <;> fin_cases j <;> (
    norm_num [entry4,form,line,NativeTransferSystem.unit,triple,Fin.sum_univ_succ,
      sum_range_succ,J,V,wa]
    set q := 1+z 0-Real.sqrt 3*z 1
    rw [abs_le]
    constructor <;> field_simp <;> linarith only [a,p])

#print axioms block4
#print axioms diff4
end
end NativeTransferVector
