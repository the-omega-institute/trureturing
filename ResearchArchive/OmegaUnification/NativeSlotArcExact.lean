import NativeSlotArcCover
namespace NativeSlotArcExact
open NativeSlotRational NativeSlotFiber NativeSlotOrbit NativeSlotJoint NativeSlotArcCover
noncomputable section

theorem upper (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ w : List Gate, w.length ≤ 1 ∧ d (direct w) (arc t) ≤ 2-Real.sqrt 2 := by
  obtain ⟨h,n⟩ := circle t ht
  have z : (arc t).2.1 = 0 := rfl
  by_cases a : Real.sqrt 2/2 ≤ (arc t).1
  · refine ⟨[],by decide,?_⟩
    rw [show direct [] = (1,0,0) by norm_num [direct,image,axisQ,evalQ]]
    simp only [d,z]
    linarith
  by_cases b : (arc t).1 ≤ -(Real.sqrt 2/2)
  · refine ⟨[6],by decide,?_⟩
    rw [direct,read,show view (state [6]) = (-4,0,0) by decide]
    simp only [d,scale,z]
    push_cast
    linarith
  refine ⟨[2],by decide,?_⟩
  have c : (arc t).2.2 ≤ -(Real.sqrt 2/2) := by
    by_contra! j
    push Not at a b
    nlinarith [mul_pos (sub_pos.mpr a) (sub_pos.mpr b),
      mul_nonneg (neg_nonneg.mpr n) (sub_nonneg.mpr j.le),
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [direct,read,show view (state [2]) = (0,0,-4) by decide]
  simp only [d,scale,z]
  push_cast
  linarith


def mid := (1-Real.sqrt 2/2)/2
theorem inside : mid ∈ Set.Icc (0:ℝ) 1 := by
  unfold mid
  constructor <;> nlinarith [Real.sqrt_nonneg 2,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem lower (w : List Gate) :
    2-Real.sqrt 2 ≤ d (direct w) (arc mid) := by
  obtain ⟨h,n⟩ := circle mid inside
  have x : (arc mid).1 = Real.sqrt 2/2 := by simp only [arc,mid]; ring
  have y : (arc mid).2.1 = 0 := rfl
  have z : (arc mid).2.2 = -(Real.sqrt 2/2) := by
    rw [x] at h
    have a := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have j : (arc mid).2.2^2 = (Real.sqrt 2/2)^2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp j with p|p
    · linarith [Real.sqrt_nonneg 2]
    · exact p
  have check : ∀ q ∈ NativeSlotGate.units,
      view q = (4,0,0) ∨ view q = (-4,0,0) ∨ view q = (0,4,0) ∨
      view q = (0,-4,0) ∨ view q = (0,0,4) ∨ view q = (0,0,-4) := by decide +kernel
  rw [direct,read]
  rcases check (state w) (NativeSlotGate.invariant _) with e|e|e|e|e|e <;>
    rw [e] <;> simp only [d,scale,x,y,z] <;> push_cast <;>
    linarith [Real.sqrt_nonneg 2,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem sharp : IsLeast {D : ℝ | ∀ t ∈ Set.Icc (0:ℝ) 1,
    ∃ w : List Gate, d (direct w) (arc t) ≤ D} (2-Real.sqrt 2) := by
  constructor
  · intro t ht
    obtain ⟨w,_,e⟩ := upper t ht
    exact ⟨w,e⟩
  · intro D h
    obtain ⟨w,e⟩ := h mid inside
    exact (lower w).trans e

#print axioms upper
#print axioms inside
#print axioms lower
#print axioms sharp
end
end NativeSlotArcExact
