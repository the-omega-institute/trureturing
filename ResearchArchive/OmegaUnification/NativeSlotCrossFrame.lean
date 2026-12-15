import NativeSlotFrame
namespace NativeSlotCrossFrame
open NativeSlotFrame NativeSlotSymmetry NativeSlotLocalGap
noncomputable section
set_option maxHeartbeats 5000000

def adj (x y : H) := mul (conjH x) y

theorem rightCross (x w y z : H) :
    ∑ j : Fin 8, dot y (mul x (conjH (rot j.val))) * dot z (mul w (conjH (rot j.val))) =
    8*dot (adj x y) (adj w z) := by
  norm_num [Fin.sum_univ_succ,dot,mul,rot,sg,conjH,adj]
  ring

theorem mixed (x w y z : H) :
    ∑ i : Fin 8, ∑ j : Fin 8, NativeSlotFrame.read x y i j * NativeSlotFrame.read w z i j =
      256*dot x w*dot y z := by
  simp only [NativeSlotFrame.read,action,rightCross]
  norm_num [Fin.sum_univ_succ,dot,mul,rot,sg,conjH,adj]
  ring


def applyP (x : H) (f : Fin 8 → Fin 8 → ℝ) (i j : Fin 8) :=
  ∑ k : Fin 8, ∑ l : Fin 8, proj x i j k l * f k l

theorem transfer (x w z : H) (p : 0 < dot x x) (i j : Fin 8) :
    applyP x (NativeSlotFrame.read w z) i j =
    dot x w / dot x x * NativeSlotFrame.read x z i j := by
  have e := mixed x w (gate (addr i j) x) z
  unfold NativeSlotFrame.read at e
  unfold applyP proj NativeSlotFrame.read
  simp only [div_mul_eq_mul_div,← Finset.sum_div]
  rw [e]
  field_simp
  unfold dot
  ring


theorem roundTrip (x w z : H) (p : 0 < dot x x) (q : 0 < dot w w) (i j : Fin 8) :
    applyP x (applyP w (NativeSlotFrame.read x z)) i j =
    (dot x w)^2 / (dot x x * dot w w) * NativeSlotFrame.read x z i j := by
  have s : dot w x = dot x w := by unfold dot; ring
  have lin (a : ℝ) (f : Fin 8 → Fin 8 → ℝ) :
      applyP x (fun k l => a*f k l) i j = a*applyP x f i j := by
    unfold applyP
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  have t : applyP w (NativeSlotFrame.read x z) =
      fun k l => dot w x / dot w w * NativeSlotFrame.read w z k l :=
    funext fun k => funext fun l => transfer w x z q k l
  rw [t,lin,transfer x w z p,s]
  ring

#print axioms mixed
#print axioms transfer
#print axioms roundTrip
end
end NativeSlotCrossFrame
