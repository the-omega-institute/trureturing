import NativeSlotOrthogonal
namespace NativeSlotTwoProjections
open NativeSlotCollision NativeSlotRawCollision NativeSlotOrthogonal
noncomputable section

def mean (x : Samples) := (x.center + ∑ i, (x.left i+x.right i))/37
def evenPart (x : Samples) : Samples :=
  ⟨x.center,fun i => (x.left i+x.right i)/2,fun i => (x.left i+x.right i)/2⟩
def removeMean (x : Samples) : Samples :=
  ⟨x.center-mean x,fun i => x.left i-mean x,fun i => x.right i-mean x⟩

theorem evenMean (x : Samples) : mean (evenPart x) = mean x := by
  simp [mean,evenPart,add_halves]

theorem zero (x : Samples) : mean (removeMean x) = 0 := by
  have e (i) : x.left i-mean x+(x.right i-mean x) = x.left i+x.right i-2*mean x := by ring
  rw [mean]
  simp only [removeMean]
  simp_rw [e]
  rw [Finset.sum_sub_distrib]
  norm_num [Finset.sum_const,mean]
  ring

theorem evenProjection (x y : Samples) :
    evenPart (evenPart x) = evenPart x ∧ dot (evenPart x) y = dot x (evenPart y) := by
  constructor
  · simp [evenPart,add_halves]
  simp only [dot,evenPart]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem subtract (x y : Samples) :
    dot (removeMean x) y = dot x y - 37*mean x*mean y := by
  have e (i) : (x.left i-mean x)*y.left i+(x.right i-mean x)*y.right i =
      x.left i*y.left i+x.right i*y.right i-mean x*(y.left i+y.right i) := by ring
  simp only [dot,removeMean,e,Finset.sum_sub_distrib,← Finset.mul_sum]
  unfold mean
  ring

theorem symm (x y : Samples) : dot x y = dot y x := by
  simp only [dot,mul_comm]

theorem meanProjection (x y : Samples) :
    removeMean (removeMean x) = removeMean x ∧ dot (removeMean x) y = dot x (removeMean y) := by
  constructor
  · unfold removeMean at *
    have e := zero x
    unfold removeMean at e
    simp [e]
  rw [subtract,symm x (removeMean y),subtract,symm y x]
  ring

theorem commute (x : Samples) : removeMean (evenPart x) = evenPart (removeMean x) := by
  rw [removeMean,evenMean]
  simp [evenPart,removeMean]
  funext i
  ring

theorem oneTwo (t : ℝ) (p : 0 < t) (x : Samples) :
    project t x = evenPart (removeMean x) ∧ project t x = removeMean (evenPart x) := by
  have e (i : Fin 18) : t * observe t x i = (x.left i+x.right i)-2*x.center := by
    unfold observe
    field_simp
  have c : center t (observe t x) = x.center-mean x := by
    unfold center
    simp_rw [e]
    rw [Finset.sum_sub_distrib]
    norm_num [mean,Finset.sum_const]
    ring
  rw [commute,and_self]
  simp only [project,lift,c,evenPart,removeMean,Samples.mk.injEq]
  refine ⟨True.intro,?_,?_⟩
  all_goals
    funext i
    rw [e]
    ring

theorem stepIndependent (t s : ℝ) (p : 0 < t) (q : 0 < s) (x : Samples) :
    project t x = project s x := (oneTwo t p x).1.trans (oneTwo s q x).1.symm

#print axioms evenProjection
#print axioms meanProjection
#print axioms oneTwo
#print axioms stepIndependent
#print axioms commute
end
end NativeSlotTwoProjections
