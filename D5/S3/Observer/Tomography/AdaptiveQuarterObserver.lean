/- GID: D5/S3/Observer/Tomography/AdaptiveQuarterObserver
   generality: G
   mirror-B: D5/B/S3/Observer/Tomography/AdaptiveQuarterObserver
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Four adaptive quadrature means identify an oriented rotation despite an unknown common bias and response. -/

import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace D5.S3.Observer.Tomography.AdaptiveQuarterObserver

variable {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A reference and an oriented pair of quadrature means measured with the same detector. -/
private def Fits (x y z w c s : K) : Prop :=
  ∃ o a b : K, 0 < a^2+b^2 ∧ c^2+s^2=1 ∧
    x=o+a ∧ y=o+b ∧ z=o+a*c+b*s ∧ w=o+b*c-a*s

private theorem readout (x y z w c s : K) (h : Fits x y z w c s) :
    let v := y+w-x-z
    let u := z+w-x-y
    (v^2+u^2)*c=v^2-u^2 ∧ (v^2+u^2)*s=2*v*u := by
  obtain ⟨o,a,b,_,unit,rfl,rfl,rfl,rfl⟩ := h
  dsimp only
  let v := (o+b)+(o+b*c-a*s)-(o+a)-(o+a*c+b*s)
  let u := (o+a*c+b*s)+(o+b*c-a*s)-(o+a)-(o+b)
  change (v^2+u^2)*c=v^2-u^2 ∧ (v^2+u^2)*s=2*v*u
  have h₁ : c*v+s*u=v := by dsimp [v,u]; linear_combination (b-a)*unit
  have h₂ : s*v-c*u=u := by dsimp [v,u]; linear_combination (-a-b)*unit
  exact ⟨by linear_combination v*h₁-u*h₂, by linear_combination u*h₁+v*h₂⟩

private theorem regular (x y z w c s c' s' : K)
    (h : Fits x y z w c s) (h' : Fits x y z w c' s') (away : ¬(z=y ∧ w=x)) :
    c=c' ∧ s=s' := by
  let v := y+w-x-z
  let u := z+w-x-y
  have hn : v^2+u^2 ≠ 0 := by
    intro h₀
    have hv : v=0 := by
      by_contra hn
      nlinarith [sq_pos_of_ne_zero hn, sq_nonneg u]
    have hu : u=0 := by
      by_contra hn
      nlinarith [sq_pos_of_ne_zero hn, sq_nonneg v]
    dsimp [v,u] at hv hu
    exact away ⟨by linarith, by linarith⟩
  obtain ⟨hc,hs⟩ := readout x y z w c s h
  obtain ⟨hc',hs'⟩ := readout x y z w c' s' h'
  exact ⟨mul_left_cancel₀ hn (hc.trans hc'.symm), mul_left_cancel₀ hn (hs.trans hs'.symm)⟩

private theorem fixedPair (x y c s : K) (h : Fits x y x y c s) : c=1 ∧ s=0 := by
  obtain ⟨o,a,b,hpos,_,hx,hy,hz,hw⟩ := h
  have hc : (a^2+b^2)*(c-1)=0 := by linear_combination a*(hx-hz)+b*(hy-hw)
  have hs : (a^2+b^2)*s=0 := by linear_combination b*(hx-hz)-a*(hy-hw)
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left hpos.ne'),
    (mul_eq_zero.mp hs).resolve_left hpos.ne'⟩

/-- The first three readings select the sign of the fourth quarter turn.
The reversed direct pair uses the complementary angle with coordinates (s,c). -/
private def AdaptiveFits (x y z w c s : K) : Prop :=
  if |z-x| ≤ |z-y| then Fits x y z w c s else Fits y x z w s c

/-- Two nonzero calibrated responses yielding the same four adaptive readings
must have the same relative rotation, even when their common biases differ. -/
private theorem identifies (x y z w c s c' s' : K)
    (h : AdaptiveFits x y z w c s) (h' : AdaptiveFits x y z w c' s') :
    c=c' ∧ s=s' := by
  unfold AdaptiveFits at h h'
  split at h <;> rename_i branch
  · simp only [ite_eq_left branch] at h'
    by_cases swap : z=y ∧ w=x
    · obtain ⟨hz,hw⟩ := swap
      subst z
      subst w
      have eqx : y=x := sub_eq_zero.mp (by simpa using branch)
      subst y
      obtain ⟨hc,hs⟩ := fixedPair _ _ _ _ h
      obtain ⟨hc',hs'⟩ := fixedPair _ _ _ _ h'
      exact ⟨hc.trans hc'.symm,hs.trans hs'.symm⟩
    · exact regular _ _ _ _ _ _ _ _ h h' swap
  · simp only [ite_eq_right branch] at h'
    have away : ¬(z=x ∧ w=y) := by
      rintro ⟨rfl,_⟩
      exact branch (by simp)
    exact (regular _ _ _ _ _ _ _ _ h h' away).symm

/-- The physical ordering is the same on both branches. Only the sign of
the fourth centered reading changes. -/
def Trace (x y z w c s : K) : Prop :=
  ∃ o a b : K, 0 < a^2+b^2 ∧ c^2+s^2=1 ∧
    x=o+a ∧ y=o+b ∧ z=o+a*c+b*s ∧
    w=(if |z-x| ≤ |z-y| then o+b*c-a*s else o+a*s-b*c)

omit [IsStrictOrderedRing K] in
private theorem fits_of_trace (x y z w c s : K) (h : Trace x y z w c s) :
    AdaptiveFits x y z w c s := by
  obtain ⟨o,a,b,amp,unit,hx,hy,hz,hw⟩ := h
  unfold AdaptiveFits
  split <;> rename_i branch
  · exact ⟨o,a,b,amp,unit,hx,hy,hz,by simpa only [ite_eq_left branch] using hw⟩
  · refine ⟨o,b,a,?_,?_,hy,hx,?_,?_⟩
    · simpa only [add_comm] using amp
    · simpa only [add_comm] using unit
    · rw [hz]; ring
    · simpa only [ite_eq_right branch] using hw

/-- Positive visibility, an oriented unit rotation and four observed scalars
suffice to identify both rotation coordinates over any linearly ordered commutative ring. -/
theorem trace_identifies (x y z w c s c' s' : K)
    (h : Trace x y z w c s) (h' : Trace x y z w c' s') : c=c' ∧ s=s' :=
  identifies _ _ _ _ _ _ _ _ (fits_of_trace _ _ _ _ _ _ h) (fits_of_trace _ _ _ _ _ _ h')

end D5.S3.Observer.Tomography.AdaptiveQuarterObserver
