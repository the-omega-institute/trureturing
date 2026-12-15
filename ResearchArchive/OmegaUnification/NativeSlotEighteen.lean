import NativeSlotDirectional
namespace NativeSlotEighteen
open NativeSlotDirectional NativeSlotCycle NativeSlotProjectedCorner
noncomputable section
abbrev Vec := Fin 18 → ℝ

theorem minimal (m : ℕ) (L : Vec →ₗ[ℝ] (Fin m → ℝ)) (h : Function.Injective L) :
    18 ≤ m := by
  simpa [Vec] using LinearMap.finrank_le_finrank_of_injective h

theorem edge (y h : ℝ) :
    scan y h (-1) = scan y h 0 + (scan y h 0 + scan y h 17)/17 ∧
    scan y h 18 = scan y h 17 + (scan y h 0 + scan y h 17)/17 := by
  constructor <;> unfold scan <;>
    rw [← add_div,div_right_comm,← add_div] <;> apply congrArg (fun z : ℝ => z/18) <;>
    rw [← Finset.sum_add_distrib,Finset.sum_div,← Finset.sum_add_distrib] <;>
    apply Finset.sum_congr rfl <;> intro i _
  all_goals
    have a : (i.val:ℝ) ≤ 17 := by exact_mod_cast (show i.val ≤ 17 by omega)
    have b : (0:ℝ) ≤ i.val := by positivity
    simp only [sub_zero,abs_of_nonneg b,abs_of_nonpos (sub_nonpos.mpr a),
      abs_of_nonneg (show 0 ≤ (i.val:ℝ)- -1 by linarith),
      abs_of_nonpos (show (i.val:ℝ)-18 ≤ 0 by linarith)]
    ring

theorem recover (y h z g : ℝ)
    (eq : ∀ i : Fin 18, scan y h i.val = scan z g i.val) (k : Fin 18) :
    atom (y+k.val*h) = atom (z+k.val*g) := by
  have left : scan y h (k.val-1 : ℝ) = scan z g (k.val-1 : ℝ) := by
    by_cases a : k.val = 0
    · have r := eq 0
      have s := eq 17
      norm_num at r s
      rw [a,Nat.cast_zero,zero_sub,(edge y h).1,(edge z g).1,r,s]
    have r := eq ⟨k.val-1,by omega⟩
    simpa only [Nat.cast_sub (show 1 ≤ k.val by omega),Nat.cast_one] using r
  have right : scan y h (k.val+1 : ℝ) = scan z g (k.val+1 : ℝ) := by
    by_cases a : k.val = 17
    · have r := eq 0
      have s := eq 17
      norm_num at r s
      rw [a,show ((17:ℕ):ℝ)+1 = 18 by norm_num,(edge y h).2,(edge z g).2,r,s]
    simpa only [Nat.cast_add,Nat.cast_one] using eq ⟨k.val+1,by omega⟩
  have e := isolate y h k
  rw [left,right,eq k,isolate] at e
  exact mul_right_cancel₀ (pow_ne_zero k.val (by norm_num : (-1:ℝ) ≠ 0))
    ((div_left_inj' (by norm_num : (9:ℝ) ≠ 0)).mp e.symm)

#print axioms minimal
#print axioms recover
end
end NativeSlotEighteen
