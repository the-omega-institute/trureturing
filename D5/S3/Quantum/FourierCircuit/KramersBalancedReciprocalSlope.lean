/- GID: D5/S3/Quantum/FourierCircuit/KramersBalancedReciprocalSlope
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/KramersBalancedReciprocalSlope
   mirror-E: none(waiver:balanced-real-reciprocal-slope)
   anchors: []
   utility: none
   digest: Exact balanced real reciprocal Fourier constraints force proportional transverse profiles. -/
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
namespace D5.S3.Quantum.FourierCircuit.KramersBalancedReciprocalSlope

private def sum3 (x : Fin 3→ℝ) := x 0+x 1+x 2
private def dot3 (x y : Fin 3→ℝ) := x 0*y 0+x 1*y 1+x 2*y 2

/-- Exact real reciprocal chart from one rowwise commuting unit
diagonal after the collinear transverse phase normalization.
x is the reciprocal real beta component, r the scalar part divided
by beta, and k the axial-to-transverse ratio. The determinant
constraint is the imaginary alpha correlation; the weighted
quadratic is its real correlation. -/
def reciprocalChart (x r k : Fin 3→ℝ) : Prop :=
  (∀ i,x i≠0) ∧ sum3 x=0 ∧
  (∀ i,r i^2+k i^2=x i^2-1) ∧
  (x 0*(r 1*k 2-r 2*k 1)-r 0*(x 1*k 2-x 2*k 1)+
    k 0*(x 1*r 2-x 2*r 1)=0) ∧
  x 2*(r 0*r 1+k 0*k 1)+x 0*(r 1*r 2+k 1*k 2)+
    x 1*(r 2*r 0+k 2*k 0)=0

private theorem reciprocal_moment (x r k : Fin 3→ℝ)
    (h : reciprocalChart x r k) :
    sum3 r*dot3 x r+sum3 k*dot3 x k=3*x 0*x 1*x 2 := by
  obtain ⟨_,hx,hn,_,hq⟩ := h
  unfold sum3 at hx
  unfold sum3 dot3
  linear_combination x 0*hn 0+x 1*hn 1+x 2*hn 2+
    (r 0*r 1+r 1*r 2+r 2*r 0+k 0*k 1+k 1*k 2+k 2*k 0
      -1+x 0^2+x 1^2+x 2^2-x 0*x 1-x 1*x 2-x 2*x 0)*hx-hq

/-- A balanced signed axial-to-transverse ratio forces the actual
nonzero reciprocal-beta vector onto its own real line. This
excludes the independent-only balanced rank-one subfamily once
applied to U,V,U-star V; full rowwise frame assembly is written. -/
theorem actual_balanced_reciprocal_proportional (x r k : Fin 3→ℝ)
    (h : reciprocalChart x r k) (hk : sum3 k=0) :
    ∃ c : ℝ,∀ i,k i=c*x i := by
  obtain ⟨hnz,hx,hunit,hdet,hcorr⟩ := h
  have hm := reciprocal_moment x r k ⟨hnz,hx,hunit,hdet,hcorr⟩
  have hr : sum3 r≠0 := by
    intro hz
    rw [hz,hk,zero_mul,zero_mul,add_zero] at hm
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hnz 0)) (hnz 1)) (hnz 2)) hm.symm
  have he : (sum3 r)*(x 0*k 1-x 1*k 0)=0 := by
    unfold sum3 at *
    linear_combination -hdet+(r 0*k 1-r 1*k 0)*hx+
      (x 0*r 1-x 1*r 0)*hk
  have h01 := (mul_eq_zero.mp he).resolve_left hr
  refine ⟨k 0/x 0,?_⟩
  intro i
  fin_cases i
  · change k 0=k 0/x 0*x 0
    field_simp [hnz 0]
  · change k 1=k 0/x 0*x 1
    field_simp [hnz 0]
    linear_combination h01
  · change k 2=k 0/x 0*x 2
    field_simp [hnz 0]
    unfold sum3 at hx hk
    linear_combination x 0*hk-k 0*hx-h01

/-- Two reciprocal profiles in the balanced case must lie on the
same nonzero slope line, so their real beta weights have a common
nonzero ratio. No column phase angles are approximated. -/
theorem actual_balanced_reciprocal_common_ratio
    (x r y p k : Fin 3→ℝ)
    (hx : reciprocalChart x r k) (hy : reciprocalChart y p k)
    (hk : sum3 k=0) (hk0 : ∃ i,k i≠0) :
    ∃ R : ℝ,R≠0 ∧ ∀ i,1/y i=R*(1/x i) := by
  obtain ⟨a,ha⟩ := actual_balanced_reciprocal_proportional x r k hx hk
  obtain ⟨b,hb⟩ := actual_balanced_reciprocal_proportional y p k hy hk
  obtain ⟨i,hi⟩ := hk0
  have ha0 : a≠0 := by intro hz; exact hi (by rw [ha i,hz,zero_mul])
  have hb0 : b≠0 := by intro hz; exact hi (by rw [hb i,hz,zero_mul])
  refine ⟨b/a,div_ne_zero hb0 ha0,?_⟩
  intro j
  have he : a*x j=b*y j := (ha j).symm.trans (hb j)
  field_simp [hx.1 j,hy.1 j,ha0]
  linear_combination he

#print axioms actual_balanced_reciprocal_proportional
#print axioms actual_balanced_reciprocal_common_ratio
end D5.S3.Quantum.FourierCircuit.KramersBalancedReciprocalSlope
