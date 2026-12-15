import NativeSlotFrame
namespace NativeSlotParityFrame
open NativeSlotLocalGap NativeSlotFrame
noncomputable section
set_option maxHeartbeats 4000000

def cols (odd : Bool) : Fin 4 → Fin 8 :=
  if odd then ![1,2,4,7] else ![0,3,5,6]

theorem splitRight (odd : Bool) (x y z : H) :
    ∑ j : Fin 4, dot y (mul x (conjH (rot (cols odd j).val))) *
      dot z (mul x (conjH (rot (cols odd j).val))) = 4*dot x x*dot y z := by
  cases odd <;> norm_num [Fin.sum_univ_succ,cols,dot,mul,rot,sg,conjH] <;> ring

theorem half (odd : Bool) (x y z : H) (i : Fin 8) :
    ∑ j : Fin 4, NativeSlotFrame.read x y i (cols odd j) * NativeSlotFrame.read x z i (cols odd j) =
      16*dot x x*dot y z := by
  simp only [NativeSlotFrame.read,action]
  rw [splitRight]
  have m (a b : H) : dot (mul a b) (mul a b) = dot a a * dot b b := by
    unfold dot mul
    ring
  have sq (n : ℕ) : sg n * sg n = 1 := by unfold sg; split <;> norm_num
  rw [m]
  simp [dot,rot,sq]
  left
  ring

theorem decode (odd : Bool) (x y z : H) (i : Fin 8) (p : 0 < dot x x) :
    (∑ j : Fin 4, NativeSlotFrame.read x y i (cols odd j) * NativeSlotFrame.read x z i (cols odd j)) /
      (16*dot x x) = dot y z := by
  rw [half,mul_div_cancel_left₀ _ (by positivity : 16*dot x x ≠ 0)]

#print axioms half
#print axioms decode
end
end NativeSlotParityFrame
