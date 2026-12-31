/- GID: D5/S1/Recurrence/Glampe/GlampeReciprocalRootRecognition
   generality: I
   mirror-B: D5/B/S1/Recurrence/Glampe/GlampeReciprocalRootRecognition
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.LinearRecurrence]
   utility: none
   digest: Actual real reciprocal gibonacci multiplier classification over all characteristic-zero fields without root-existence assumptions. -/

import D5.S1.Recurrence.Glampe.GlampeReciprocalMultipliers
import D5.S1.Recurrence.Glampe.GlampeCoefficientDescent
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace D5.S1.Recurrence.Glampe.GlampeReciprocalRootRecognition
open D5.S1.Recurrence.Glampe.GlampeGeneralMultipliers
open D5.S1.Recurrence.Glampe.GlampeCoefficientDescent
open D5.S1.Recurrence.Glampe.GlampeReciprocalMultipliers

theorem real_distinct_roots (r s : ℤ) (hD : 0<r^2+4*s) :
    ∃ alpha beta : ℝ, alpha≠beta ∧ alpha+beta=(r:ℝ) ∧ alpha*beta= -(s:ℝ) ∧
      alpha^2=(r:ℝ)*alpha+(s:ℝ) ∧ beta^2=(r:ℝ)*beta+(s:ℝ) := by
  have hD' : 0<(r:ℝ)^2+4*(s:ℝ) := by exact_mod_cast hD
  let t := Real.sqrt ((r:ℝ)^2+4*(s:ℝ))
  have ht : 0<t := Real.sqrt_pos.2 hD'
  have he : t^2=(r:ℝ)^2+4*(s:ℝ) := Real.sq_sqrt (le_of_lt hD')
  refine ⟨((r:ℝ)+t)/2,((r:ℝ)-t)/2,?_,?_,?_,?_,?_⟩
  · intro h; linarith
  · ring
  · linear_combination -he/4
  · linear_combination he/4
  · linear_combination he/4

theorem reciprocal_real_roots_large (r s : ℤ) (hD : 0<r^2+4*s)
    (hs : s=1 ∨ s=-1) (hn : ¬(1-r-s=0 ∨ 1+r-s=0)) :
    ∃ alpha beta : ℝ, alpha≠beta ∧ alpha+beta=(r:ℝ) ∧
      (alpha*beta=1 ∨ alpha*beta=-1) ∧ 1<alpha^2 ∧
      alpha^2=(r:ℝ)*alpha+(s:ℝ) ∧ beta^2=(r:ℝ)*beta+(s:ℝ) := by
  obtain ⟨u,v,hd,hsum,hprod,hu,hv⟩ := real_distinct_roots r s hD
  have hp : u*v=1 ∨ u*v=-1 := by
    rcases hs with h|h <;> simp [h,hprod]
  have hsq : u^2*v^2=1 := by
    rw [←mul_pow]
    rcases hp with h|h <;> norm_num [h]
  have hune : u^2≠1 := by
    intro h
    have hh : u=1 ∨ u=-1 := by
      have hz : (u-1)*(u+1)=0 := by nlinarith
      rcases mul_eq_zero.mp hz with h'|h'
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rcases hh with hh|hh
    · have he : (1:ℝ)-(r:ℝ)-(s:ℝ)=0 := by rw [hh] at hu; linarith
      exact hn (Or.inl (by exact_mod_cast he))
    · have he : (1:ℝ)+(r:ℝ)-(s:ℝ)=0 := by rw [hh] at hu; linarith
      exact hn (Or.inr (by exact_mod_cast he))
  by_cases h : 1<u^2
  · exact ⟨u,v,hd,hsum,hp,h,hu,hv⟩
  · have hlt : u^2<1 := lt_of_le_of_ne (le_of_not_gt h) hune
    have hlarge : 1<v^2 := by
      by_contra hh
      have hle : v^2≤1 := le_of_not_gt hh
      have hmul : u^2*v^2≤u^2 := by nlinarith [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hle)]
      linarith
    exact ⟨v,u,hd.symm,by rw [add_comm,hsum],by rw [mul_comm]; exact hp,hlarge,hv,hu⟩

theorem reciprocal_all_fields_iff {K : Type*} [Field K] [CharZero K]
    (a b r s : ℤ) (hD : 0<r^2+4*s) (hs : s=1 ∨ s=-1)
    (hn : ¬(1-r-s=0 ∨ 1+r-s=0))
    (hab : a≠0 ∨ b≠0) (hng : ¬(a≠0 ∧ b^2=r*a*b+s*a^2)) (k : ℕ) (hk : 2≤k) :
    Admits K a b r s k ↔ 2*b=r*a ∨ a=0 ∧ Odd k := by
  obtain ⟨alpha,beta,hd,hsum,hp,hlarge,ha,hb⟩ := reciprocal_real_roots_large r s hD hs hn
  rw [admits_field_iff_rat,←admits_field_iff_rat (K:=ℝ)]
  exact actual_reciprocal_multiplier_iff_of_roots a b r s alpha beta ha hb hd hsum hlarge hp hab hng k hk

end D5.S1.Recurrence.Glampe.GlampeReciprocalRootRecognition
