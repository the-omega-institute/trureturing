import NativeSlotWeightedOrder
namespace NativeSlotMatchedWeights
open NativeSlotCollision NativeSlotRawCollision NativeSlotOrthogonal NativeSlotTwoProjections NativeSlotWeightedOrder
noncomputable section

def mean (w x : Samples) : V := fun i =>
  (w.left i*x.left i+w.right i*x.right i)/(w.left i+w.right i)

def pair (w x : Samples) : Samples := ⟨x.center,mean w x,mean w x⟩

def dotW (w x y : Samples) := w.center*x.center*y.center +
  ∑ i, (w.left i*x.left i*y.left i+w.right i*x.right i*y.right i)

variable (w : Samples) (h : ∀ i, w.left i+w.right i ≠ 0)
include h

theorem conserve (x : Samples) : avg w (pair w x) = avg w x := by
  unfold avg
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [pair,mean]
  field_simp [h i]

theorem commute (x : Samples) : remove w (pair w x) = pair w (remove w x) := by
  rw [remove,conserve w h]
  simp only [pair,remove,Samples.mk.injEq,mean]
  refine ⟨trivial,?_,?_⟩
  all_goals funext i; simp only [mean]; field_simp [h i]; ring

theorem twice (x : Samples) : pair w (pair w x) = pair w x := by
  have e : mean w (pair w x) = mean w x := by
    funext i
    change (w.left i*mean w x i+w.right i*mean w x i)/(w.left i+w.right i) = _
    rw [div_eq_iff (h i)]
    ring
  rw [pair,e]
  rfl

omit h in
theorem adjoint (x y : Samples) : dotW w (pair w x) y = dotW w x (pair w y) := by
  unfold dotW
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [pair,mean]
  ring

omit h in
theorem centered (x y : Samples) :
    dotW w (remove w x) y = dotW w x y - avg w x * avg w y := by
  have e (i) : w.left i*(x.left i-avg w x)*y.left i+w.right i*(x.right i-avg w x)*y.right i =
      (w.left i*x.left i*y.left i+w.right i*x.right i*y.right i)-
      avg w x*(w.left i*y.left i+w.right i*y.right i) := by ring
  simp only [dotW,remove,e,Finset.sum_sub_distrib,← Finset.mul_sum]
  unfold avg
  ring

omit h in
theorem centerAdjoint (x y : Samples) : dotW w (remove w x) y = dotW w x (remove w y) := by
  have sym (a b : Samples) : dotW w a b = dotW w b a := by
    simp [dotW,mul_assoc,mul_comm,mul_left_comm]
  rw [centered,sym x (remove w y),centered,sym y x,mul_comm (avg w y)]

theorem changeReading (x : Samples) (t : ℝ) (ht : 0 < t) (i) :
    observe t (remove w (pair w x)) i - observe t x i =
    (w.left i-w.right i)*(x.left i-x.right i)/((w.left i+w.right i)*t) := by
  simp only [observe,remove,pair,mean]
  field_simp [h i,ht.ne']
  ring

theorem preserve (t : ℝ) (ht : 0 < t) :
    (∀ x, observe t (remove w (pair w x)) = observe t x) ↔ ∀ i, w.left i = w.right i := by
  constructor
  · intro a i
    let x : Samples := ⟨0,fun _ => 1,fun _ => 0⟩
    have b := changeReading w h x t ht i
    rw [a,sub_self,eq_div_iff (mul_ne_zero (h i) ht.ne')] at b
    simpa [x,sub_eq_zero] using b.symm
  intro a x
  funext i
  apply sub_eq_zero.mp
  rw [changeReading w h x t ht,a i]
  simp

#print axioms commute
#print axioms twice
#print axioms adjoint
#print axioms centerAdjoint
#print axioms preserve
end
end NativeSlotMatchedWeights
