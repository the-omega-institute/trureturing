import NativeSlotInfimum
import Mathlib.NumberTheory.Real.Irrational
namespace NativeSlotClosed
open NativeSlotRational NativeSlotFiber NativeSlotOrbit NativeSlotSearch NativeSlotJoint
open NativeSlotArcExact NativeSlotArcBudget NativeSlotFailure NativeSlotInfimum
noncomputable section

theorem strict (x : R) :
    margin*((direct [2]).1-(arc mid).1) ≠ A*((arc mid).1-(embed x).1) := by
  intro h
  have u : (direct [2]).1 = 0 := by
    rw [direct,NativeSlotOrbit.read,show view (state [2]) = (0,0,-4) by decide]
    norm_num [scale]
  have v : (arc mid).1 = Real.sqrt 2/2 := by simp only [arc,mid]; ring
  rw [u,v,margin] at h
  have j : A*(x.1:ℝ) = NativeSlotArcBudget.B*(Real.sqrt 2/2) := by
    simp only [embed] at h
    linarith
  have e := congrArg (fun t : ℝ => t^2) j
  rw [mul_pow,mul_pow,div_pow,constants.2.1,constants.2.2.1,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at e
  have p : (x.1:ℝ) ≠ 0 := by intro l; rw [l] at e; norm_num at e
  apply irrational_sqrt_two
  refine ⟨2-1/(3*x.1^2),?_⟩
  push_cast
  field_simp
  linarith

theorem closedBall (x : R) (b : d (arc mid) (embed x) ≤ margin^2) :
    success x [2] := by
  obtain ⟨p,e,f,q⟩ := constants
  have k (i j l : ℝ) :
      A*margin*(i-l)^2 ≤ (A+margin)*(margin*(i-j)^2+A*(j-l)^2) := by
    linarith only [sq_nonneg (margin*(i-j)-A*(j-l))]
  have h : A*margin*d (direct [2]) (embed x) <
      (A+margin)*(margin*d (direct [2]) (arc mid)+A*d (arc mid) (embed x)) := by
    unfold d
    linarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr (strict x)),
      k (direct [2]).2.1 (arc mid).2.1 (embed x).2.1,
      k (direct [2]).2.2 (arc mid).2.2 (embed x).2.2]
  apply decodeOK
  apply lt_of_mul_lt_mul_left _ (mul_pos p q).le
  calc
    _ < _ := h
    _ ≤ (A+margin)*(margin*A^2+A*margin^2) := by
      rw [distance]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left b p.le))
        (add_pos p q).le
    _ = A*margin*(2/3) := by rw [← f]; unfold margin; ring

theorem exact (D : ℝ) :
    (∀ x : R, d (arc mid) (embed x) ≤ D → success x [2]) ↔ D ≤ margin^2 := by
  constructor
  · intro h
    by_contra! p
    obtain ⟨x,a,b⟩ := approach D p
    exact b (h x a.le)
  · exact fun h x j => closedBall x (j.trans h)

#print axioms strict
#print axioms closedBall
#print axioms exact
end
end NativeSlotClosed
