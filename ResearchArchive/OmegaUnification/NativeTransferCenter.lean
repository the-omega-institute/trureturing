import NativeTransferDiff
namespace NativeTransferCenter
open NativeTransferRoot NativeTransferClear NativeTransferBox NativeTransferSystem
open NativeTransferPerron NativeTransferBudget NativeTransferRayleigh Finset
noncomputable section

theorem sqrt_bounds :
    1.73205080756887729352744634150587236694280525381038 ≤ Real.sqrt 3 ∧
    Real.sqrt 3 ≤ 1.73205080756887729352744634150587236694280525381039 := by
  constructor
  · rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  · rw [Real.sqrt_le_iff]
    norm_num

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
theorem first (i : Fin 4) : |cleared center ⟨i.val,by omega⟩| ≤ radius/8 := by
  fin_cases i <;> (
    norm_num [cleared,denominator,NativeTransferSystem.residual,form,line,NativeTransferSystem.unit,
      budget,NativeTransferBudget.slope,triple,vec4,vec5,center,radius,Fin.sum_univ_succ,sum_range_succ]
    have h : 0 < 5265827178719375107933507242074887852082976581 / 5000000000000000000000000000000000000000000000 +
        -(Real.sqrt 3 * (144627026831941877399442852885892139289452803 / 1000000000000000000000000000000000000000000000)) := by
      linarith [sqrt_bounds.2]
    set q := 5265827178719375107933507242074887852082976581 / 5000000000000000000000000000000000000000000000 +
        -(Real.sqrt 3 * (144627026831941877399442852885892139289452803 / 1000000000000000000000000000000000000000000000))
    rw [← abs_mul,abs_le]
    constructor <;> field_simp <;> subst q <;> linarith [sqrt_bounds.1,sqrt_bounds.2,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)])

theorem second (i : Fin 4) : |cleared center ⟨i.val+4,by omega⟩| ≤ radius/8 := by
  fin_cases i <;> (
    norm_num [cleared,denominator,NativeTransferSystem.residual,form,line,NativeTransferSystem.unit,
      budget,NativeTransferBudget.slope,triple,vec4,vec5,center,radius,Fin.sum_univ_succ,sum_range_succ]
    have h : 0 < 1 + -(Real.sqrt 3 * (265827178719375107933507242074887852082976581 / 5000000000000000000000000000000000000000000000)) +
        144627026831941877399442852885892139289452803 / 1000000000000000000000000000000000000000000000 := by
      linarith [sqrt_bounds.2]
    set q := 1 + -(Real.sqrt 3 * (265827178719375107933507242074887852082976581 / 5000000000000000000000000000000000000000000000)) +
        144627026831941877399442852885892139289452803 / 1000000000000000000000000000000000000000000000
    rw [mul_assoc,← abs_mul]
    rw [← abs_of_pos (show (0:ℝ) < 1497240578219771123732680376626087137132560149 / 1250000000000000000000000000000000000000000000 by norm_num)]
    rw [← abs_mul,abs_le]
    constructor <;> field_simp <;> subst q <;> linarith [sqrt_bounds.1,sqrt_bounds.2,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)])

theorem ninth : |cleared center 8| ≤ radius/8 := by
  norm_num [cleared,denominator,NativeTransferSystem.residual,form,line,NativeTransferSystem.unit,
    budget,NativeTransferBudget.slope,triple,vec4,vec5,center,radius,Fin.sum_univ_succ,sum_range_succ]

#print axioms second
#print axioms ninth
#print axioms first
end
end NativeTransferCenter
