/- GID: D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeAlternateBalancedJet
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeAlternateBalancedJet
   mirror-E: none(waiver:fixed-original-four-source-chart)
   anchors: []
   utility: none
   digest: A second genuine balanced phase has zero calibrated first derivative and two positive opposite overlap jets. -/
import D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeRankTwoCubic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

open scoped ComplexConjugate
namespace D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeAlternateBalancedJet
open D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeRankTwoCubic
local notation "cc" => starRingEnd ℂ
local notation "I" => Complex.I

def A : F → ℂ := ![1,1,1,1]
def D : F → ℂ := ![1,I,-1,-I]
def P : F → ℂ := ![-2*I,2-2*I,2,0]
def W : F → ℂ := ![-2*I,2-2*I,2,0]
noncomputable def C (i j : F) : ℂ := comp A D i j / 2
noncomputable def J (i j : F) : ℂ := (cc (A i)*P j+cc (P i)*A j+cc (D i)*W j+cc (W i)*D j)/2
noncomputable def Q (i j : F) : ℂ :=
  2*source (1/2) i j^2*J i j +
    4*source (1/2) i j*((1-phase i*cc (phase j))/2)*C i j

/-- This balanced baseline really is a unit-site, rank-at-most-two companion:
the common factor normalization is the exact square root of two. -/
theorem alternate_balanced_unit_sites :
    (∀ i, C i i=1) ∧
    C = comp (fun i => A i/(Real.sqrt 2:ℂ)) (fun i => D i/(Real.sqrt 2:ℂ)) := by
  constructor
  · intro i
    fin_cases i <;> apply Complex.ext <;>
      norm_num [C,comp,A,D,Complex.add_re,Complex.add_im,Complex.mul_re,
        Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.div_re,Complex.div_im]
  · funext i j
    have hsq : (Real.sqrt 2)^2=(2:ℝ) := Real.sq_sqrt (by norm_num)
    have hsq' : ((Real.sqrt 2:ℝ):ℂ)^2=(2:ℂ) := by exact_mod_cast hsq
    simp only [C,comp,map_div₀,Complex.conj_ofReal,div_mul_div_comm]
    rw [←pow_two,hsq']
    ring

/-- The actual balanced calibrated slack is a rank-one outer product. -/
theorem alternate_balanced_rank_one :
    calibrated (1/2) (1/2) C = fun i j => D i*cc (D j)/2 := by
  funext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [calibrated,C,comp,A,D,source,phase,pow_two,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
      Complex.neg_re,Complex.neg_im,Complex.div_re,Complex.div_im]

/-- The factor jet has zero diagonal, but both favorable opposite overlap
derivatives are strictly positive; the entire calibrated first jet is zero. -/
theorem alternate_balanced_first_order_counterexample :
    (∀ i, J i i=0) ∧ (J 0 2).re=2 ∧ (J 1 3).re=2 ∧ (∀ i j, Q i j=0) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    fin_cases i <;> apply Complex.ext <;>
      norm_num [J,P,W,A,D,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,
        Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.neg_re,Complex.neg_im,
        Complex.div_re,Complex.div_im]
  · norm_num [J,P,W,A,D,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,
        Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.neg_re,Complex.neg_im,
        Complex.div_re,Complex.div_im]
  · norm_num [J,P,W,A,D,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,
        Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.neg_re,Complex.neg_im,
        Complex.div_re,Complex.div_im]
  · intro i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      norm_num [Q,J,P,W,C,comp,A,D,source,phase,pow_two,Complex.add_re,Complex.add_im,
        Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
        Complex.neg_re,Complex.neg_im,Complex.div_re,Complex.div_im]

#print axioms alternate_balanced_unit_sites
#print axioms alternate_balanced_rank_one
#print axioms alternate_balanced_first_order_counterexample

noncomputable def cirComp (s a : ℝ) (i j : F) : ℂ :=
  (1/2+(s:ℂ)+(a:ℂ)) + (1/2-(s:ℂ)-(a:ℂ))*cc (D i)*D j

private def mode₂ : F → ℂ := ![1,-1,1,-1]
private def mode₃ : F → ℂ := ![1,-I,-1,I]

set_option maxHeartbeats 4000000 in
theorem two_mode_evaluations (s a t : ℝ) :
    (test (calibrated ((1-s)/2) t (cirComp s a)) mode₂).re =
      4*(2*(s-1)^2*a+s^2*(2*s-3)) ∧
    (test (calibrated ((1-s)/2) t (cirComp s a)) mode₃).re =
      4*(-2*(s+1)^2*a-s^2*(2*s+3)) := by
  constructor
  · norm_num [test,Fin.sum_univ_succ,mode₂,calibrated,cirComp,source,phase,D,pow_two,
      Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,
      Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.neg_re,Complex.neg_im,
      Complex.div_re,Complex.div_im]
    ring
  · norm_num [test,Fin.sum_univ_succ,mode₃,calibrated,cirComp,source,phase,D,pow_two,
      Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,
      Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.neg_re,Complex.neg_im,
      Complex.div_re,Complex.div_im]
    ring

/-- No choice of the two circulant Fourier weights repairs the alternate
first-order zero for nonzero physical imbalance. -/
theorem alternate_circulant_branch_impossible (s a t : ℝ)
    (hs : s ≠ 0) (hlo : -1≤s) (hhi : s≤1) :
    ¬ Positive (calibrated ((1-s)/2) t (cirComp s a)) := by
  intro hp
  obtain ⟨hE,hO⟩ := two_mode_evaluations s a t
  have h₂ := hp mode₂
  have h₃ := hp mode₃
  rw [hE] at h₂
  rw [hO] at h₃
  have hs2 : 0 < s^2 := sq_pos_of_ne_zero hs
  have hn : s^2*(2*s-3)<0 := mul_neg_of_pos_of_neg hs2 (by linarith)
  have hq : 0<s^2*(2*s+3) := mul_pos hs2 (by linarith)
  by_cases ha : 0≤a
  · have hbad := mul_nonneg (sq_nonneg (s+1)) ha
    linarith
  · have hbad := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (s-1)) (le_of_not_ge ha)
    linarith

#print axioms two_mode_evaluations
#print axioms alternate_circulant_branch_impossible

noncomputable def secondComp (u v : F → ℂ) (i j : F) : ℂ :=
  (comp P W i j + cc (A i)*u j + cc (u i)*A j + cc (D i)*v j + cc (v i)*D j)/2

noncomputable def tilt (i j : F) : ℂ := (1-phase i*cc (phase j))/2
noncomputable def secondSlack (u v : F → ℂ) (i j : F) : ℂ :=
  2*source (1/2) i j^2*secondComp u v i j +
    4*source (1/2) i j*tilt i j*J i j + 2*(tilt i j)^2*C i j

set_option maxHeartbeats 16000000 in
/-- The exact second coefficient remains negative on at least one balanced
null probe, even allowing arbitrary noncirculant second factor increments.
The four local second norm coefficients need only sum to zero. -/
theorem noncirculant_second_jet_obstruction (u v : F → ℂ)
    (hu : (secondComp u v 0 0).re+(secondComp u v 1 1).re+
      (secondComp u v 2 2).re+(secondComp u v 3 3).re=0) :
    (test (secondSlack u v) mode₂).re + (test (secondSlack u v) mode₃).re = -24 := by
  norm_num [secondComp,comp,P,W,A,D,Complex.add_re,Complex.add_im,Complex.sub_re,
    Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.neg_re,Complex.neg_im,Complex.div_re,Complex.div_im] at hu
  norm_num [test,Fin.sum_univ_succ,secondSlack,secondComp,tilt,mode₂,mode₃,C,J,comp,
    P,W,A,D,source,phase,pow_two,Complex.add_re,Complex.add_im,Complex.sub_re,
    Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.neg_re,Complex.neg_im,Complex.div_re,Complex.div_im]
  linarith only [hu]

#print axioms noncirculant_second_jet_obstruction
noncomputable def PD (r : ℝ) (i : F) : ℂ := P i + (![1,-1,1,-1] : F → ℂ) i * (r:ℂ)/2
noncomputable def WD (r : ℝ) (i : F) : ℂ := W i + (![-1,I,1,-I] : F → ℂ) i * (r:ℂ)/2
noncomputable def JD (r : ℝ) (i j : F) : ℂ :=
  (cc (A i)*PD r j+cc (PD r i)*A j+cc (D i)*WD r j+cc (WD r i)*D j)/2
noncomputable def familyComp (r : ℝ) (u v : F → ℂ) (i j : F) : ℂ :=
  (comp (PD r) (WD r) i j + cc (A i)*u j + cc (u i)*A j + cc (D i)*v j + cc (v i)*D j)/2

noncomputable def familySlack (r : ℝ) (u v : F → ℂ) (i j : F) : ℂ :=
  2*source (1/2) i j^2*familyComp r u v i j +
    4*source (1/2) i j*tilt i j*JD r i j + 2*(tilt i j)^2*C i j

set_option maxHeartbeats 16000000 in
/-- The exact second coefficient remains negative on at least one balanced
null probe, even allowing arbitrary noncirculant second factor increments.
The four local second norm coefficients need only sum to zero. -/
theorem split_family_second_jet_obstruction (r : ℝ) (u v : F → ℂ)
    (hu : (familyComp r u v 0 0).re+(familyComp r u v 1 1).re+
      (familyComp r u v 2 2).re+(familyComp r u v 3 3).re=0) :
    (test (familySlack r u v) mode₂).re + (test (familySlack r u v) mode₃).re = -24 + 4*r^2 := by
  norm_num [familyComp,PD,WD,comp,P,W,A,D,Complex.add_re,Complex.add_im,Complex.sub_re,
    Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.neg_re,Complex.neg_im,Complex.div_re,Complex.div_im] at hu
  norm_num [test,Fin.sum_univ_succ,familySlack,familyComp,tilt,mode₂,mode₃,C,JD,PD,WD,comp,
    P,W,A,D,source,phase,pow_two,Complex.add_re,Complex.add_im,Complex.sub_re,
    Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.neg_re,Complex.neg_im,Complex.div_re,Complex.div_im]
  linear_combination 2 * hu

#print axioms split_family_second_jet_obstruction
theorem split_family_overlaps (r : ℝ) :
    (JD r 0 2).re = 2+r ∧ (JD r 1 3).re = 2-r := by
  constructor <;> norm_num [JD,PD,WD,A,D,P,W,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.neg_re,
    Complex.neg_im,Complex.div_re,Complex.div_im] <;> ring

theorem split_family_pressure_bound (r : ℝ) (u v : F → ℂ)
    (hu : (familyComp r u v 0 0).re+(familyComp r u v 1 1).re+
      (familyComp r u v 2 2).re+(familyComp r u v 3 3).re=0)
    (hx : 0 ≤ (JD r 0 2).re) (hy : 0 ≤ (JD r 1 3).re) :
    (test (familySlack r u v) mode₂).re + (test (familySlack r u v) mode₃).re ≤ -8 := by
  obtain ⟨h0,h1⟩ := split_family_overlaps r
  rw [h0] at hx
  rw [h1] at hy
  rw [split_family_second_jet_obstruction _ _ _ hu]
  nlinarith only [mul_nonneg hx hy]

#print axioms split_family_pressure_bound
end D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeAlternateBalancedJet
