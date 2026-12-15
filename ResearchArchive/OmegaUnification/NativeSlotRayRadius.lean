import Mathlib.Analysis.InnerProductSpace.PiL2
import NativeSlotRotorProbe
namespace NativeSlotRayRadius
open NativeSlotRotorProbe
open scoped RealInnerProductSpace
noncomputable section
abbrev E := EuclideanSpace ℝ (Fin 4)
def vec (q : Q) : E := !₂[(q.a:ℝ),q.b,q.c,q.d]
def v (i : Fin 64) := vec (out i)
theorem pairing (i j : Fin 64) : ⟪v i,v j⟫ = (dot (out i) (out j) : ℝ) := by
  simp [v,vec,PiLp.inner_apply,Fin.sum_univ_succ,dot]
  ring

theorem length (i : Fin 64) : ‖v i‖^2 = 33680 := by
  rw [← real_inner_self_eq_norm_sq,pairing,NativeSlotRotorProbe.norm]
  norm_num

theorem sep (i j : Fin 64) (h : i ≠ j) : |⟪v i,v j⟫| ≤ 30984 := by
  rw [pairing]
  have b := bound i j h
  unfold score at b
  have c : |dot (out i) (out j)| ≤ (30984:ℤ) := by rw [abs_le]; constructor <;> omega
  exact_mod_cast c

theorem unique (z : E) (i : Fin 64) (h : 32332*‖z‖^2 < ⟪z,v i⟫^2)
    (j : Fin 64) (ne : i ≠ j) : |⟪z,v j⟫| < |⟪z,v i⟫| := by
  obtain ⟨a,b⟩ := abs_le.mp (sep i j ne)
  have c (w : E) (p : ‖w‖^2 ≤ 129328) : |⟪z,w⟫| < 2*|⟪z,v i⟫| := by
    apply lt_of_le_of_lt (abs_real_inner_le_norm z w)
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow,mul_pow,sq_abs]
    linarith [mul_le_mul_of_nonneg_left p (sq_nonneg ‖z‖)]
  have m := c (v i+v j) (by rw [norm_add_sq_real,length,length]; linarith)
  have n := c (v i-v j) (by rw [norm_sub_sq_real,length,length]; linarith)
  rw [inner_add_right,abs_lt] at m
  rw [inner_sub_right,abs_lt] at n
  rw [abs_lt]
  rcases le_total 0 ⟪z,v i⟫ with t|t
  · rw [abs_of_nonneg t] at *
    constructor <;> linarith
  rw [abs_of_nonpos t] at *
  constructor <;> linarith

theorem boundary : ∃ z : E, z ≠ 0 ∧
    ⟪z,v 1⟫^2 = 32332*‖z‖^2 ∧ ⟪z,v 32⟫^2 = 32332*‖z‖^2 := by
  have d : dot (out 1) (out 32) = 30984 := by decide +kernel
  have e : ⟪v 1,v 32⟫ = 30984 := by rw [pairing,d]; norm_num
  have n : ‖v 1+v 32‖^2 = 129328 := by rw [norm_add_sq_real,length,length,e]; norm_num
  refine ⟨v 1+v 32,?_,?_,?_⟩
  · intro h
    rw [h] at n
    norm_num at n
  · rw [inner_add_left,real_inner_self_eq_norm_sq,length,real_inner_comm (v 1) (v 32),e,n]
    norm_num
  rw [inner_add_left,real_inner_self_eq_norm_sq,length,e,n]
  norm_num

#print axioms boundary
#print axioms unique
end
end NativeSlotRayRadius
