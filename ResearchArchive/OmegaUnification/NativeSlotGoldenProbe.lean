import NativeSlotRayRadius
namespace NativeSlotGoldenProbe
open NativeSlotRotorProbe NativeSlotRayRadius
open scoped RealInnerProductSpace
noncomputable section

def act (i : Fin 64) (q : Q) := mul (mul (rotor (i.val/8)) q) (NativeSlotRotorProbe.star (rotor (i.val%8)))
def u (i : Fin 64) := act i ⟨22,1,7,0⟩
def w (i : Fin 64) := act i ⟨0,3,-1,0⟩
def ray (i : Fin 64) := vec (u i) + Real.sqrt 5 • vec (w i)
def A (i j : Fin 64) := dot (u i) (u j) + 5*dot (w i) (w j)
def B (i j : Fin 64) := dot (u i) (w j) + dot (w i) (u j)

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
theorem diag : ∀ i, A i i = 9344 ∧ B i i = -128 := by decide +kernel
theorem pair : A 0 18 = 7616 ∧ B 0 18 = 320 := by decide +kernel
theorem ends : ∀ i j, i ≠ j →
    (A i j+2*B i j).natAbs ≤ 8256 ∧ (4*A i j+9*B i j).natAbs ≤ 33344 := by decide +kernel

theorem innerVec (x y : Q) : ⟪vec x,vec y⟫ = (dot x y : ℝ) := by
  simp [vec,PiLp.inner_apply,Fin.sum_univ_succ,dot]
  ring

theorem expand (i j : Fin 64) :
    ⟪ray i,ray j⟫ = (A i j : ℝ)+Real.sqrt 5*(B i j : ℝ) := by
  simp only [ray,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,innerVec,A,B]
  push_cast
  linear_combination (dot (w i) (w j) : ℝ) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)

theorem limits : 2 ≤ Real.sqrt 5 ∧ Real.sqrt 5 ≤ 9/4 := by
  constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5),Real.sqrt_nonneg 5]

theorem raw (i j : Fin 64) (ne : i ≠ j) :
    |⟪ray i,ray j⟫| ≤ 7616+320*Real.sqrt 5 := by
  obtain ⟨a,b⟩ := ends i j ne
  have f : |A i j+2*B i j| ≤ (8256:ℤ) := by rw [abs_le]; constructor <;> omega
  have g : |4*A i j+9*B i j| ≤ (33344:ℤ) := by rw [abs_le]; constructor <;> omega
  have h : |(A i j:ℝ)+2*B i j| ≤ 8256 := by exact_mod_cast f
  have k : |4*(A i j:ℝ)+9*B i j| ≤ 33344 := by exact_mod_cast g
  obtain ⟨l,r⟩ := abs_le.mp h
  obtain ⟨s,t⟩ := abs_le.mp k
  have x : 0 ≤ 9-4*Real.sqrt 5 := by linarith [limits.2]
  have y := sub_nonneg.mpr limits.1
  rw [expand,abs_le]
  constructor
  · linarith [mul_le_mul_of_nonneg_left l x,mul_le_mul_of_nonneg_left s y]
  linarith [mul_le_mul_of_nonneg_left r x,mul_le_mul_of_nonneg_left t y]

theorem sq (i : Fin 64) : ‖ray i‖^2 = 9344-128*Real.sqrt 5 := by
  rw [← real_inner_self_eq_norm_sq,expand,(diag i).1,(diag i).2]
  push_cast
  ring

def corr (i j : Fin 64) := |⟪ray i,ray j⟫|/(‖ray i‖*‖ray j‖)

theorem formula (i j : Fin 64) : corr i j = |⟪ray i,ray j⟫|/(9344-128*Real.sqrt 5) := by
  have e : ‖ray i‖ = ‖ray j‖ := by
    nlinarith [sq i,sq j,norm_nonneg (ray i),norm_nonneg (ray j)]
  unfold corr
  rw [e,← pow_two,sq]

theorem exactMax : (∀ i j, i ≠ j → corr i j ≤ (18+Real.sqrt 5)/22) ∧
    corr 0 18 = (18+Real.sqrt 5)/22 := by
  have p : 0 < 9344-128*Real.sqrt 5 := by linarith [limits.2]
  have e : (18+Real.sqrt 5)/22*(9344-128*Real.sqrt 5) = 7616+320*Real.sqrt 5 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  constructor
  · intro i j ne
    rw [formula,div_le_iff₀ p,e]
    exact raw i j ne
  rw [formula,div_eq_iff p.ne',e,expand,pair.1,pair.2]
  push_cast
  rw [abs_of_pos (by positivity)]
  ring

#print axioms exactMax
#print axioms ends
end
end NativeSlotGoldenProbe
