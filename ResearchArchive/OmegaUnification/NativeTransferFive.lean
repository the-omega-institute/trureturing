import NativeTransferVector
namespace NativeTransferFive
open NativeTransferVector NativeTransferLambda
open NativeTransferSparse NativeTransferRoot NativeTransferBounds NativeTransferClear
open NativeTransferBox NativeTransferDiff NativeTransferPerron NativeTransferBudget
open NativeTransferSystem Metric Finset
noncomputable section

theorem move5 (z : E) (j : Fin 4) (t : ℝ) :
    vec5 (shift z ⟨7+j.val,by omega⟩ t) =
      fun k => vec5 z k + t * NativeTransferSystem.unit j.val k := by
  funext k
  unfold vec5 NativeTransferSystem.unit
  by_cases h : k < 4
  · simp [h,shift,axis,Fin.ext_iff,eq_comm]
  · simp [h,show j.val ≠ k by omega]

def entry5 (z : E) (i : Fin 5) (j : Fin 4) :=
  form 5 (fun k => ¬ k.val < 6) (w z) (NativeTransferSystem.unit j.val)
    (NativeTransferSystem.unit i.val) - z 2 * NativeTransferSystem.unit j.val i.val

theorem diff5 (z : E) (hz : z ∈ closedBall center radius) (i : Fin 5) (j : Fin 4) :
    jac z ⟨i.val+4,by omega⟩ ⟨7+j.val,by omega⟩ =
      (denominator z ⟨i.val+4,by omega⟩) * entry5 z i j := by
  let r : I := ⟨i.val+4,by omega⟩
  let c : I := ⟨7+j.val,by omega⟩
  have f (t : ℝ) : cleared (shift z c t) r =
      cleared z r + t * ((denominator z ⟨i.val+4,by omega⟩) * entry5 z i j) := by
    have eq (k : I) (hk : k.val < 4) : shift z c t k = z k := by
      have h : k ≠ c := by unfold c; intro e; rw [e] at hk; simp at hk; omega
      simp [shift,axis,h]
    have a : ¬ r.val < 4 := by simp [r]
    have a' : r.val < 9 := by simp [r]; omega
    have b : vec5 (shift z c t) = _ := move5 z j t
    simp only [cleared,denominator,NativeTransferSystem.residual,a,a',ite_true,ite_false,eq 0 (by decide),
      eq 1 (by decide),eq 2 (by decide),b,affine,entry5,w,r,Nat.add_sub_cancel]
    ring
  have d := along z hz r c
  simp only [f] at d
  apply d.unique
  simpa using ((hasDerivAt_id' (0:ℝ)).mul_const ((denominator z ⟨i.val+4,by omega⟩) * entry5 z i j)).const_add
    (cleared z r)

def b (z : E) := 1+z 1-Real.sqrt 3*z 0
def c (z : E) := 1+z 0+z 1

def value (z : E) (i : Fin 5) (j : Fin 4) :=
  if i.val = 4 then c z + 2 else
  if i.val = j.val then c z*b z*z 2 - c z*b z - (3+3*(i.val:ℝ))*c z - b z
  else -(c z*b z) - 2*c z

set_option maxHeartbeats 9000000 in
theorem exact5 (z : E) (hz : z ∈ closedBall center radius) (i : Fin 5) (j : Fin 4) :
    jac z ⟨i.val+4,by omega⟩ ⟨7+j.val,by omega⟩ = value z i j := by
  rw [diff5 z hz i j]
  obtain ⟨_,h,hc⟩ := scales z hz
  have pc : 0 < c z := by unfold c; linarith
  have pb : 0 < b z := by
    by_contra! e
    have t := mul_nonpos_of_nonneg_of_nonpos pc.le e
    unfold b c at t
    linarith
  have wb (k : Fin 16) (hk : 6 ≤ k.val) : w z k =
      if (triple k).2.1 = 4 then c z else b z := by
    fin_cases k <;> norm_num at hk <;>
      norm_num [w,budget,NativeTransferBudget.slope,triple,b,c] <;> ring
  have e : Real.sqrt 3*z 0-z 1-1 = -(b z) := by unfold b; ring
  have ec : 1+z 0+z 1 = c z := rfl
  fin_cases i <;> fin_cases j <;> (
    norm_num [entry5,form,line,NativeTransferSystem.unit,triple,Fin.sum_univ_succ,
      sum_range_succ,wb,denominator,e,ec,value]
    field_simp
    all_goals ring)

theorem tight (z : E) (hz : z ∈ closedBall center radius) :
    (0.053165435 ≤ z 0 ∧ z 0 ≤ 0.053165436) ∧
    (0.144627026 ≤ z 1 ∧ z 1 ≤ 0.144627027) ∧
    (22.029862531 ≤ z 2 ∧ z 2 ≤ 22.029862532) := by
  have h (i : I) := (norm_le_pi_norm (z-center) i).trans
    (show ‖z-center‖ ≤ radius by rw [← dist_eq_norm]; exact hz)
  have a := h 0
  have d := h 1
  have e := h 2
  norm_num [Pi.sub_apply,Real.norm_eq_abs,abs_le,center,radius] at a d e
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

set_option maxHeartbeats 5000000 in
theorem block5 (z : E) (hz : z ∈ closedBall center radius) (i : Fin 5) (j : Fin 4) :
    |jac z ⟨i.val+4,by omega⟩ ⟨7+j.val,by omega⟩ -
      J ⟨i.val+4,by omega⟩ ⟨7+j.val,by omega⟩| ≤ 1/5000 := by
  rw [exact5 z hz i j]
  obtain ⟨x,y,l⟩ := tight z hz
  have s : 1.732050807 ≤ Real.sqrt 3 ∧ Real.sqrt 3 ≤ 1.732050808 := by
    constructor <;> linarith [NativeTransferCenter.sqrt_bounds]
  have u := prod _ _ _ _ _ _ (by norm_num) (by norm_num) s x
  have hb : 1+0.144627026-1.732050808*0.053165436 ≤ b z ∧
      b z ≤ 1+0.144627027-1.732050807*0.053165435 := by unfold b; constructor <;> linarith
  have hc : 1.197792461 ≤ c z ∧ c z ≤ 1.197792463 := by unfold c; constructor <;> linarith
  have p := prod _ _ _ _ _ _ (by norm_num) (by norm_num) hc hb
  have q := prod _ _ _ _ _ _ (by norm_num) (by norm_num) p l
  fin_cases i <;> fin_cases j <;> (
    norm_num [value,J,V,abs_le]
    constructor <;> linarith only [hb,hc,p,q])

theorem places : ∀ i j : I, V i j ≠ 0 → j ≠ 2 → 2 ≤ j.val → i.val < 9 →
    (i.val < 4 ∧ 4 ≤ j.val ∧ j.val < 7) ∨ (4 ≤ i.val ∧ 7 ≤ j.val) := by
  decide +kernel

theorem remaining (near : ∀ z ∈ closedBall center radius, ∀ i j,
    V i j ≠ 0 → j ≠ 2 → (j.val < 2 ∨ 9 ≤ i.val) → |jac z i j - J i j| ≤ 1/5000) :
    ∃! z, z ∈ closedBall center radius ∧ NativeTransferSystem.residual z = 0 ∧ optimal z := by
  apply NativeTransferLambda.remaining
  intro z hz i j h e
  by_cases t : j.val < 2 ∨ 9 ≤ i.val
  · exact near z hz i j h e t
  rcases places i j h e (by omega) (by omega) with ⟨a,d,g⟩ | ⟨a,d⟩
  · have r := block4 z hz ⟨i.val,a⟩ ⟨j.val-4,by omega⟩
    simpa only [Nat.add_sub_of_le d,Fin.eta] using r
  · have r := block5 z hz ⟨i.val-4,by omega⟩ ⟨j.val-7,by omega⟩
    simpa only [Nat.sub_add_cancel a,Nat.add_sub_of_le d,Fin.eta] using r

#print axioms remaining
#print axioms block5
#print axioms exact5
#print axioms diff5
end
end NativeTransferFive
