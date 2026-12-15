import NativeSlotSearch
namespace NativeSlotArcCover
open NativeSlotRational NativeSlotFiber NativeSlotOrbit NativeSlotJoint NativeSlotSearch
noncomputable section

theorem circle (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (arc t).1^2 + (arc t).2.2^2 = 1 ∧ (arc t).2.2 ≤ 0 := by
  simp only [arc]
  constructor
  · rw [mul_pow,mul_pow,Real.sq_sqrt ht.1,Real.sq_sqrt (sub_nonneg.mpr ht.2)]
    ring
  · exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)) (by positivity)

theorem coverArc (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ w : List Gate, w.length ≤ 1 ∧ d (direct w) (arc t) < 47/80 := by
  obtain ⟨h,n⟩ := circle t ht
  have z : (arc t).2.1 = 0 := rfl
  by_cases a : 113/160 < (arc t).1
  · refine ⟨[],by decide,?_⟩
    rw [show direct [] = (1,0,0) by norm_num [direct,image,axisQ,evalQ]]
    simp only [d,z]
    linarith
  by_cases b : (arc t).1 < -(113/160)
  · refine ⟨[6],by decide,?_⟩
    rw [direct,read,show view (state [6]) = (-4,0,0) by decide]
    simp only [d,scale,z]
    push_cast
    linarith
  refine ⟨[2],by decide,?_⟩
  have c : (arc t).2.2 < -(113/160) := by
    by_contra! j
    push Not at a b
    nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b),
      mul_nonneg (neg_nonneg.mpr n) (sub_nonneg.mpr j)]
  rw [direct,read,show view (state [2]) = (0,0,-4) by decide]
  simp only [d,scale,z]
  push_cast
  linarith

theorem perturb (u v x : V) (a : d u v < 47/80) (b : d v x ≤ 1/400) :
    d u x < 2/3 := by
  have k (i j l : ℝ) :
      (i-l)^2 ≤ 16/15*(i-j)^2+16*(j-l)^2 := by
    nlinarith [sq_nonneg ((i-j)-15*(j-l))]
  unfold d at *
  linarith only [a,b,k u.1 v.1 x.1,k u.2.1 v.2.1 x.2.1,k u.2.2 v.2.2 x.2.2]

theorem recover (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ w : List Gate, w.length ≤ 1 ∧ d (direct w) (arc t) < 47/80 ∧
      ∀ x : R, d (arc t) (embed x) ≤ 1/400 →
        let v := decodeWord x (encode x w)
        evalQ w = evalQ v ∨ evalQ w = -evalQ v := by
  obtain ⟨w,a,b⟩ := coverArc t ht
  exact ⟨w,a,b,fun x h => decodeOK x w (perturb _ _ _ b h)⟩

#print axioms circle
#print axioms coverArc
#print axioms perturb
#print axioms recover
end
end NativeSlotArcCover
