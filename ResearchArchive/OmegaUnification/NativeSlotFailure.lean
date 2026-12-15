import NativeSlotArcBudget
namespace NativeSlotFailure
open NativeSlotRational NativeSlotFiber NativeSlotOrbit NativeSlotSuffix NativeSlotSearch NativeSlotJoint NativeSlotArcExact

theorem result (p : List Gate → Bool) (l : List (List Gate)) :
    first p l = [] ∨ p (first p l) = true := by
  induction l with
  | nil => exact Or.inl rfl
  | cons w l ih =>
    rw [first]
    split
    · exact Or.inr (by assumption)
    · exact ih

def success (x : R) (w : List Gate) :=
  let v := decodeWord x (encode x w)
  evalQ w = evalQ v ∨ evalQ w = -evalQ v

theorem criterion (x : R) (w : List Gate) (h : direct w ≠ direct []) :
    success x w ↔ d (direct w) (embed x) < 2/3 := by
  refine ⟨?_,decodeOK x w⟩
  intro ok
  let v := decodeWord x (encode x w)
  have a : direct w = direct v := (complete w v).mpr ok []
  have j : v = [] ∨ (near x v && (encode x v == encode x w)) = true :=
    result (fun k => near x k && (encode x k == encode x w)) samples
  rcases j with e|e
  · exact (h (a.trans (congrArg direct e))).elim
  rw [a]
  simp only [Bool.and_eq_true] at e
  exact (test x v).mp e.1

def bad : R := (75434448/100000000,0,-68754028/100000000)

theorem witness : ¬success bad [2] := by
  rw [criterion]
  · rw [← test]
    decide +kernel
  · rw [direct,direct,read,read,ne_eq,faithful.eq_iff]
    decide +kernel

theorem close : d (arc mid) (embed bad) < (51129719/1000000000:ℝ)^2 := by
  obtain ⟨h,n⟩ := NativeSlotArcCover.circle mid inside
  have x : (arc mid).1 = Real.sqrt 2/2 := by simp only [arc,mid]; ring
  have y : (arc mid).2.1 = 0 := rfl
  have z : (arc mid).2.2 = -(Real.sqrt 2/2) := by
    rw [x] at h
    have a := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have j : (arc mid).2.2^2 = (Real.sqrt 2/2)^2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp j with p|p
    · linarith [Real.sqrt_nonneg 2]
    · exact p
  have p : (141421356237309:ℝ)/100000000000000 < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  simp only [d,embed,bad,x,y,z]
  push_cast
  linarith only [p,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

#print axioms result
#print axioms criterion
#print axioms witness
#print axioms close
#eval decodeWord bad (encode bad [2])
end NativeSlotFailure
