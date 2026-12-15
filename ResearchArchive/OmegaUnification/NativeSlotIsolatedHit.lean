import NativeSlotProjectedCorner
namespace NativeSlotIsolatedHit
open Real ArithmeticFunction NativeSlotProjectedCorner NativeSlotCycle NativeSlotHeightLaw
noncomputable section

def Hit (y h : ℝ) (i : Fin 18) :=
  ∃ m : ℕ, exp (y+i.val*h) = m ∧ IsPrimePow m

theorem support (y h : ℝ) (i : Fin 18) :
    atom (y+i.val*h) ≠ 0 ↔ Hit y h i := by
  unfold atom mass Hit
  rw [mul_ne_zero_iff, and_iff_right (exp_pos _).ne']
  constructor
  · split
    next e => exact fun a => ⟨_,e,vonMangoldt_ne_zero_iff.mp a⟩
    next => simp
  rintro ⟨m,e,p⟩
  rw [e,Nat.floor_natCast,ite_eq_left rfl]
  exact vonMangoldt_ne_zero_iff.mpr p

def Separate (y h : ℝ) := ∀ i j, Hit y h i → Hit y h j → i = j

theorem small (y h : ℝ) (p : 0 < h) (w : exp (y+17*h) - exp y < 1) :
    Separate y h := by
  have bounds (i : Fin 18) : exp y ≤ exp (y+i.val*h) ∧ exp (y+i.val*h) ≤ exp (y+17*h) := by
    have l : (i.val : ℝ) ≤ 17 := by exact_mod_cast (show i.val ≤ 17 by omega)
    exact ⟨exp_le_exp.mpr (by simp only [le_add_iff_nonneg_right]; positivity),
      exp_le_exp.mpr (by gcongr)⟩
  rintro i j ⟨m,e,_⟩ ⟨n,f,_⟩
  have eq : m = n := by
    rcases lt_trichotomy m n with r|r|r
    · have a : (m:ℝ)+1 ≤ n := by exact_mod_cast r
      linarith [(bounds i).1,(bounds j).2]
    · exact r
    have a : (n:ℝ)+1 ≤ m := by exact_mod_cast r
    linarith [(bounds j).1,(bounds i).2]
  have r := exp_injective (e.trans ((congrArg Nat.cast eq).trans f.symm))
  apply Fin.ext
  exact_mod_cast mul_right_cancel₀ p.ne' (add_left_cancel r)

theorem noLoss (rh : RiemannHypothesis) (y h : ℝ) (p : 0 < y) (q : 0 ≤ h)
    (s : Separate y h) :
    DifferentiableAt ℝ (fun t => full t h) y ↔ ∀ i, ¬ Hit y h i := by
  rw [criterion rh y h p q]
  unfold projected
  constructor
  · intro e i a
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ ne => by
      have z : atom (y+j.val*h) = 0 := by
        by_contra nz
        exact ne (s j i ((support y h j).mp nz) a)
      rw [z,zero_mul])] at e
    exact div_ne_zero (mul_ne_zero ((support y h i).mpr a)
      (pow_ne_zero i.val (by norm_num : (-1:ℝ) ≠ 0))) (by norm_num : (18:ℝ) ≠ 0) e
  intro a
  rw [Finset.sum_eq_zero,zero_div]
  intro i _
  rw [not_ne_iff.mp (mt (support y h i).mp (a i)),zero_mul]

def exceptional := Set.range (fun r : ℕ × ℕ × Fin 18 × Fin 18 =>
  (log (r.1 : ℝ) - log (r.2.1 : ℝ)) /
    ((r.2.2.1.val : ℝ) - (r.2.2.2.val : ℝ)))

theorem generic :
    exceptional.Countable ∧ ∀ h ∉ exceptional, ∀ y : ℝ, Separate y h := by
  refine ⟨Set.countable_range _, ?_⟩
  rintro h out y i j ⟨m,a,_⟩ ⟨n,b,_⟩
  by_contra neq
  have nz : (i.val : ℝ) - (j.val : ℝ) ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast (show i.val ≠ j.val from fun e => neq (Fin.ext e))
  apply out
  refine ⟨(m,n,i,j),?_⟩
  dsimp
  rw [← a,← b,log_exp,log_exp,div_eq_iff nz]
  ring

#print axioms small
#print axioms noLoss
#print axioms generic
end
end NativeSlotIsolatedHit
