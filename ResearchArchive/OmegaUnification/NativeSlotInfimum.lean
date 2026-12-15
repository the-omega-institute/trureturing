import NativeSlotFailure
namespace NativeSlotInfimum
open NativeSlotRational NativeSlotFiber NativeSlotOrbit NativeSlotSearch NativeSlotJoint
open NativeSlotArcExact NativeSlotArcBudget NativeSlotFailure
noncomputable section

theorem dense (u v : V) (D : ℝ) (y : V) (a : d u y < D) (b : 2/3 < d v y) :
    ∃ x : R, d u (embed x) < D ∧ 2/3 < d v (embed x) := by
  have h : DenseRange (fun q : ℚ => (q : ℝ)) := Rat.denseRange_cast
  have e : DenseRange embed := h.prodMap (h.prodMap h)
  have c (p : V) : Continuous (d p) := by unfold d; fun_prop
  exact e.exists_mem_open ((isOpen_lt (c u) continuous_const).inter
    (isOpen_lt continuous_const (c v))) ⟨y,a,b⟩

theorem distance : d (direct [2]) (arc mid) = A^2 := by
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
  rw [direct,read,show view (state [2]) = (0,0,-4) by decide,constants.2.1]
  simp only [d,scale,x,y,z]
  push_cast
  linarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem approach (D : ℝ) (p : margin^2 < D) :
    ∃ x : R, d (arc mid) (embed x) < D ∧ ¬success x [2] := by
  obtain ⟨a,_,b,m⟩ := constants
  have j : margin < Real.sqrt D := by
    nlinarith [Real.sq_sqrt (show 0 ≤ D from (sq_nonneg margin).trans p.le),Real.sqrt_nonneg D]
  obtain ⟨s,h,k⟩ := exists_between j
  let u := direct [2]
  let v := arc mid
  let g := fun i l : ℝ => l+s/A*(l-i)
  let y := (g u.1 v.1,g u.2.1 v.2.1,g u.2.2 v.2.2)
  have e : d u v = A^2 := distance
  have t : s/A*A = s := div_mul_cancel₀ _ a.ne'
  have l : d v y < D := by
    calc
      _ = (s/A)^2*d u v := by unfold d y g; ring
      _ = s^2 := by rw [e,← mul_pow,t]
      _ < D := by nlinarith [Real.sq_sqrt (show 0 ≤ D from (sq_nonneg margin).trans p.le)]
  have r : 2/3 < d u y := by
    calc
      _ = NativeSlotArcBudget.B^2 := b.symm
      _ < (A+s)^2 := by
        unfold margin at h
        nlinarith [show 0 < NativeSlotArcBudget.B by unfold NativeSlotArcBudget.B; positivity]
      _ = (1+s/A)^2*d u v := by rw [e,← mul_pow,add_mul,one_mul,t]
      _ = _ := by unfold d y g; ring
  obtain ⟨x,f,c⟩ := dense v u D y l r
  refine ⟨x,f,?_⟩
  rw [criterion]
  · exact c.not_gt
  · rw [direct,direct,NativeSlotOrbit.read,NativeSlotOrbit.read,ne_eq,faithful.eq_iff]
    decide +kernel

theorem sharpFailure : IsGLB {D : ℝ | ∃ x : R, ¬success x [2] ∧
    d (arc mid) (embed x) = D} (margin^2) := by
  constructor
  · rintro _ ⟨x,n,rfl⟩
    by_contra! j
    apply n
    exact decodeOK x [2] (bound _ _ _ (distance.trans constants.2.1).le j)
  · intro D h
    by_contra! p
    obtain ⟨x,e,f⟩ := approach D p
    exact e.not_ge (h ⟨x,f,rfl⟩)

#print axioms sharpFailure
#print axioms dense
#print axioms distance
#print axioms approach
end
end NativeSlotInfimum
