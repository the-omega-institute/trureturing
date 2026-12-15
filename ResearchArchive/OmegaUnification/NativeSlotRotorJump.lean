import NativeSlotTwoAxes
import NativeSlotFrame
namespace NativeSlotRotorJump
open NativeSlotFrame NativeSlotLocalGap NativeSlotHeightLaw NativeSlotProjectedCorner
open NativeSlotDirectional NativeSlotIsolatedHit
noncomputable section

def signal (y h : ℝ) : H := ⟨projected y h, scan y h 0, 0, 0⟩

theorem energy (x : H) (y h : ℝ) :
    (∑ i : Fin 8, ∑ j : Fin 8, read x (signal y h) i j ^ 2) =
    256*dot x x*(projected y h ^ 2 + scan y h 0 ^ 2) := by
  simp only [sq,frame]
  simp [signal,dot]

theorem singleRow (rh : RiemannHypothesis) (y h : ℝ) (p : 0 < y) (q : 0 < h)
    (x : H) (hx : 0 < dot x x) (i : Fin 8) :
    (∑ j : Fin 8, read x (signal y h) i j ^ 2) = 0 ↔ ∀ k, ¬ Hit y h k := by
  have d : Jump (fun t => full y (h+t)) 0 (scan y h 0) := by
    simpa using measure rh y h 0 p q
  obtain ⟨l,a,b⟩ := d
  have c : DifferentiableAt ℝ (fun t => full y (h+t)) 0 ↔ scan y h 0 = 0 := by
    constructor
    · intro g
      have e := (a.derivWithin (uniqueDiffWithinAt_Iic _)).symm.trans
        (g.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic _))
      have f := (b.derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans
        (g.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici _))
      linarith
    intro z
    rw [z,add_zero] at b
    have r := a.union b
    rw [Set.Iic_union_Ici,hasDerivWithinAt_univ] at r
    exact r.differentiableAt
  rw [← NativeSlotTwoAxes.axes rh y h p q,criterion rh y h p q.le,c]
  simp only [sq,row]
  rw [mul_eq_zero,or_iff_right (by positivity : 32*dot x x ≠ 0)]
  simp only [signal,dot,mul_zero,add_zero]
  constructor
  · intro r
    constructor <;> nlinarith [sq_nonneg (projected y h),sq_nonneg (scan y h 0)]
  rintro ⟨a,b⟩
  rw [a,b]
  norm_num

theorem decode (x : H) (hx : 0 < dot x x) (y h : ℝ) (i : Fin 8) (z : H) :
    (∑ j : Fin 8, read x (signal y h) i j * read x z i j) / (32*dot x x) =
    projected y h * z.a + scan y h 0 * z.b := by
  rw [row,mul_div_cancel_left₀ _ (by positivity : 32*dot x x ≠ 0)]
  simp [signal,dot]

#print axioms energy
#print axioms singleRow
#print axioms decode
end
end NativeSlotRotorJump
