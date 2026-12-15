import NativeSlotTwoProjections
namespace NativeSlotWeightedOrder
open NativeSlotCollision NativeSlotRawCollision NativeSlotOrthogonal NativeSlotTwoProjections
noncomputable section

def avg (w x : Samples) := w.center*x.center +
  ∑ i, (w.left i*x.left i+w.right i*x.right i)

def remove (w x : Samples) : Samples :=
  ⟨x.center-avg w x,fun i => x.left i-avg w x,fun i => x.right i-avg w x⟩

def defect (w x : Samples) : ℝ :=
  (∑ i, (w.left i-w.right i)*(x.left i-x.right i))/2

theorem difference (w x : Samples) : avg w x - avg w (evenPart x) = defect w x := by
  unfold avg defect
  simp only [evenPart,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
  rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0),Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem order (w x : Samples) :
    remove w (evenPart x) = shift (evenPart (remove w x)) (defect w x) (fun _ => 0) := by
  rw [← difference]
  simp only [remove,shift,evenPart,Samples.mk.injEq]
  refine ⟨by ring,?_,?_⟩
  all_goals funext i; ring

theorem sameReadings (t : ℝ) (p : 0 < t) (w x : Samples) :
    observe t (evenPart (remove w x)) = observe t (remove w (evenPart x)) :=
  (fiber t p _ _).mpr ⟨_,_,order w x⟩

theorem exactly (w : Samples) :
    (∀ x, remove w (evenPart x) = evenPart (remove w x)) ↔
    ∀ i, w.left i = w.right i := by
  constructor
  · intro h i
    let x : Samples := ⟨0,fun j => if j = i then 1 else 0,fun _ => 0⟩
    have a := congrArg Samples.center (h x)
    rw [order] at a
    have z : defect w x = 0 := by simpa [shift] using a
    simpa [defect,x,sub_eq_zero] using z
  intro h x
  rw [order]
  have a : defect w x = 0 := by simp [defect,h]
  simp [shift,a]

theorem projection (w x : Samples)
    (h : w.center + ∑ i, (w.left i+w.right i) = 1) :
    avg w (remove w x) = 0 ∧ remove w (remove w x) = remove w x := by
  have e (i) : w.left i*(x.left i-avg w x)+w.right i*(x.right i-avg w x) =
      (w.left i*x.left i+w.right i*x.right i)-(w.left i+w.right i)*avg w x := by ring
  have z : avg w (remove w x) = 0 := by
    rw [avg]
    simp only [remove,e,Finset.sum_sub_distrib,← Finset.sum_mul]
    rw [show (∑ i, (w.left i+w.right i)) = 1-w.center by linarith]
    unfold avg
    ring
  exact ⟨z,by rw [remove,z]; simp⟩

#print axioms projection
#print axioms exactly
#print axioms sameReadings
end
end NativeSlotWeightedOrder
