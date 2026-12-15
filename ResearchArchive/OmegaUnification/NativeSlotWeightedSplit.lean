import NativeSlotWeightedLift
namespace NativeSlotWeightedSplit
open NativeSlotCollision NativeSlotRawCollision NativeSlotMatchedWeights NativeSlotWeightedLift
noncomputable section

def splitPair (w x : Samples) : Samples :=
  ⟨x.center,fun i => w.right i*(x.left i+x.right i)/(w.left i+w.right i),
    fun i => w.left i*(x.left i+x.right i)/(w.left i+w.right i)⟩

def offset (w x : Samples) := x.center - c w 1 (observe 1 x)

def trim (w x : Samples) : Samples :=
  ⟨x.center-offset w x,fun i => x.left i-2*w.right i*offset w x/(w.left i+w.right i),
    fun i => x.right i-2*w.left i*offset w x/(w.left i+w.right i)⟩

theorem pairAdj (w x y : Samples) :
    dotW w (splitPair w x) y = dotW w x (splitPair w y) := by
  unfold dotW
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [splitPair]
  ring

variable (w : Samples) (hl : ∀ i, 0 < w.left i) (hr : ∀ i, 0 < w.right i)
include hl hr

theorem totals (x : Samples) (i) :
    (splitPair w x).left i+(splitPair w x).right i = x.left i+x.right i := by
  simp only [splitPair]
  field_simp [(add_pos (hl i) (hr i)).ne']
  ring

theorem pairIdem (x : Samples) : splitPair w (splitPair w x) = splitPair w x := by
  rw [splitPair]
  simp_rw [totals w hl hr x]
  rfl

theorem trimmed (x : Samples) (i) :
    (trim w x).left i+(trim w x).right i = x.left i+x.right i-2*offset w x := by
  simp only [trim]
  field_simp [(add_pos (hl i) (hr i)).ne']
  ring

theorem invariant (x : Samples) (t : ℝ) :
    observe t (splitPair w x) = observe t x ∧ observe t (trim w x) = observe t x := by
  constructor
  · funext i
    simp only [observe,totals w hl hr]
    rfl
  funext i
  simp only [observe,trimmed w hl hr,show (trim w x).center = x.center-offset w x from rfl]
  ring

theorem trimIdem (x : Samples) : trim w (trim w x) = trim w x := by
  have e : offset w (trim w x) = 0 := by
    rw [offset,(invariant w hl hr x 1).2]
    simp [trim,offset]
  rw [trim,e]
  simp

theorem both (x : Samples) (t : ℝ) (ht : 0 < t) :
    splitPair w (trim w x) = rep w t (observe t x) ∧
    trim w (splitPair w x) = rep w t (observe t x) := by
  have a (i) : t*observe t x i = x.left i+x.right i-2*x.center :=
    mul_div_cancel₀ _ ht.ne'
  have e : c w t (observe t x) = c w 1 (observe 1 x) := by
    simp only [c,a,one_mul]
    simp [observe]
  have b : offset w (splitPair w x) = offset w x := by
    rw [offset,(invariant w hl hr x 1).1]
    rfl
  constructor
  · rw [splitPair]
    simp_rw [trimmed w hl hr x]
    simp only [rep,e,a,trim,offset,Samples.mk.injEq]
    refine ⟨by ring,?_,?_⟩
    all_goals funext i; ring
  rw [trim,b]
  simp only [rep,e,a,splitPair,offset,Samples.mk.injEq]
  refine ⟨by ring,?_,?_⟩
  all_goals funext i; ring

theorem correction (hc : 0 < w.center) (x : Samples) :
    mass w * offset w x = w.center*x.center + ∑ i, 2*k w i*(x.left i+x.right i) := by
  have hm : 0 < mass w := by
    unfold mass
    have a : 0 ≤ ∑ i, k w i := Finset.sum_nonneg fun i _ =>
      (div_pos (mul_pos (hl i) (hr i)) (add_pos (hl i) (hr i))).le
    linarith
  rw [offset,c,mul_sub,mul_div_cancel₀ _ hm.ne',mass,add_mul,mul_assoc,Finset.sum_mul,
    Finset.mul_sum,Finset.mul_sum]
  rw [sub_neg_eq_add,add_assoc,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [observe]
  ring

theorem form (hc : 0 < w.center) (x y : Samples) :
    dotW w (trim w x) y = dotW w x y - offset w x * (mass w * offset w y) := by
  have a (i) : w.left i*(trim w x).left i*y.left i+w.right i*(trim w x).right i*y.right i =
      (w.left i*x.left i*y.left i+w.right i*x.right i*y.right i) -
      offset w x*(2*k w i*(y.left i+y.right i)) := by
    simp only [trim,k]
    ring
  rw [correction w hl hr hc y]
  unfold dotW
  simp_rw [a]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum]
  simp only [trim]
  ring

theorem trimAdj (hc : 0 < w.center) (x y : Samples) :
    dotW w (trim w x) y = dotW w x (trim w y) := by
  have sym (a b : Samples) : dotW w a b = dotW w b a := by
    simp [dotW,mul_assoc,mul_comm,mul_left_comm]
  rw [form w hl hr hc,sym x (trim w y),form w hl hr hc,sym y x]
  ring

#print axioms trimAdj
#print axioms invariant
#print axioms both
#print axioms pairIdem
#print axioms trimIdem
#print axioms pairAdj
end
end NativeSlotWeightedSplit
