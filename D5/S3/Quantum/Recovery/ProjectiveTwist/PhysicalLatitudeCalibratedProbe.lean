/- GID: D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeCalibratedProbe
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeCalibratedProbe
   mirror-E: none(waiver:fixed-original-four-source-chart)
   anchors: []
   utility: none
   digest: Two exact source-null probes constrain the deficit of every physical companion. -/
import D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeRankTwoCubic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

open scoped BigOperators ComplexConjugate
namespace D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeCalibratedProbe
open D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeRankTwoCubic

local notation "cc" => starRingEnd ℂ
local notation "I" => Complex.I

def ep : F → ℂ := ![1,0,1,0]
def op : F → ℂ := ![0,1,0,1]

private theorem comp_herm (a d : F → ℂ) (i j : F) :
    comp a d j i = cc (comp a d i j) := by
  simp [comp, map_add, map_mul]
  ring

private theorem source_same (b : ℝ) (i : F) : source b i i = 1 := by
  fin_cases i <;> apply Complex.ext <;>
    norm_num [source,phase,Complex.add_re,Complex.add_im,Complex.mul_re,
      Complex.mul_im,Complex.conj_re,Complex.conj_im]

private theorem src02 (s : ℝ) : source ((1-s)/2) 0 2 = s := by
  apply Complex.ext <;>
    norm_num [source,phase,Complex.add_re,Complex.add_im,Complex.mul_re,
      Complex.mul_im,Complex.conj_re,Complex.conj_im]; ring

private theorem src20 (s : ℝ) : source ((1-s)/2) 2 0 = s := by
  apply Complex.ext <;>
    norm_num [source,phase,Complex.add_re,Complex.add_im,Complex.mul_re,
      Complex.mul_im,Complex.conj_re,Complex.conj_im]; ring

private theorem src13 (s : ℝ) : source ((1-s)/2) 1 3 = s := by
  apply Complex.ext <;>
    norm_num [source,phase,Complex.add_re,Complex.add_im,Complex.mul_re,
      Complex.mul_im,Complex.conj_re,Complex.conj_im]; ring

private theorem src31 (s : ℝ) : source ((1-s)/2) 3 1 = s := by
  apply Complex.ext <;>
    norm_num [source,phase,Complex.add_re,Complex.add_im,Complex.mul_re,
      Complex.mul_im,Complex.conj_re,Complex.conj_im]; ring

/-- Exact opposite-pair source probes: no near-balance approximation enters. -/
theorem opposite_probe_evaluations (s t : ℝ) (a d : F → ℂ)
    (hdiag : ∀ i, comp a d i i=1) :
    (test (calibrated ((1-s)/2) t (comp a d)) ep).re =
        4*(t-1/2+s^2*(comp a d 0 2).re) ∧
    (test (calibrated ((1-s)/2) t (comp a d)) op).re =
        4*(t-1/2+s^2*(comp a d 1 3).re) := by
  constructor
  · norm_num [test,ep,Fin.sum_univ_succ,calibrated,source_same,src02,src20,
      hdiag,comp_herm a d 0 2,Complex.add_re,Complex.sub_re,Complex.mul_re,
      Complex.mul_im,Complex.conj_re,Complex.conj_im,pow_two]
    ; ring
  · norm_num [test,op,Fin.sum_univ_succ,calibrated,source_same,src13,src31,
      hdiag,comp_herm a d 1 3,Complex.add_re,Complex.sub_re,Complex.mul_re,
      Complex.mul_im,Complex.conj_re,Complex.conj_im,pow_two]
    ; ring

/-- A strict improvement below one half requires *both* unweighted opposite
real overlaps to be positive; the smaller one bounds the best improvement. -/
theorem opposite_pair_deficit_bound (s t : ℝ) (a d : F → ℂ)
    (hdiag : ∀ i, comp a d i i=1)
    (hp : Positive (calibrated ((1-s)/2) t (comp a d))) :
    1/2-t ≤ s^2 * min (comp a d 0 2).re (comp a d 1 3).re := by
  obtain ⟨he,ho⟩ := opposite_probe_evaluations s t a d hdiag
  have hE := hp ep
  have hO := hp op
  rw [he] at hE
  rw [ho] at hO
  rcases le_total (comp a d 0 2).re (comp a d 1 3).re with h|h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith

/-- Convergence of just either opposite overlap at rate O(s) bounds the
possible improvement by O(s^3); all other companion coordinates are free. -/
theorem cubic_deficit_of_one_opposite (s t B : ℝ) (a d : F → ℂ) 
    (hdiag : ∀ i, comp a d i i=1)
    (hp : Positive (calibrated ((1-s)/2) t (comp a d)))
    (h : (comp a d 0 2).re ≤ B*s ∨ (comp a d 1 3).re ≤ B*s) :
    1/2-t ≤ B*s^3 := by
  have hb := opposite_pair_deficit_bound s t a d hdiag hp
  have hmn : min (comp a d 0 2).re (comp a d 1 3).re ≤ B*s := by
    rcases h with h|h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans h
  calc
    1/2-t ≤ s^2 * min (comp a d 0 2).re (comp a d 1 3).re := hb
    _ ≤ s^2*(B*s) := mul_le_mul_of_nonneg_left hmn (sq_nonneg _)
    _ = B*s^3 := by ring

#print axioms opposite_probe_evaluations
#print axioms opposite_pair_deficit_bound
#print axioms cubic_deficit_of_one_opposite

def baseA : F → ℂ := ![1,0,0,-I]
def baseD : F → ℂ := ![0,1,I,0]

def physJet (a d : F → ℂ) (i j : F) : ℂ :=
  cc (baseA i)*a j + cc (a i)*baseA j +
  cc (baseD i)*d j + cc (d i)*baseD j

noncomputable def B (i j : F) : ℂ := source (1/2) i j
noncomputable def Bd (i j : F) : ℂ := (1-phase i*cc (phase j))/2

noncomputable def slackJet (a d : F → ℂ) (k : ℝ) (i j : F) : ℂ :=
  2*B i j^2*physJet a d i j +
    4*B i j*Bd i j*comp baseA baseD i j + k

def uprobe (r : ℝ) : F → ℂ := ![1+(r:ℂ),0,1,-(r:ℂ)]
def vprobe (r : ℝ) : F → ℂ := ![1,r,1-(r:ℂ),0]

private theorem affine_nonneg_all (c x : ℝ) (h : ∀ r : ℝ, 0 ≤ c+r*x) : x=0 := by
  by_contra hx
  have hd := h (-(c+1)/x)
  have he : (-(c+1)/x)*x=-(c+1) := by field_simp
  linarith

set_option maxHeartbeats 2000000 in
private theorem u_affine (a d : F → ℂ) (k r : ℝ)
    (h0 : (physJet a d 0 0).re=0) (h2 : (physJet a d 2 2).re=0)
    (h3 : (physJet a d 3 3).re=0) :
    (test (slackJet a d k) (uprobe r)).re =
      4*k+2*r*((a 2).re + (d 3).re) := by
  norm_num [physJet,baseA,baseD,Complex.add_re,Complex.mul_re,Complex.mul_im,
    Complex.conj_re,Complex.conj_im,Complex.sub_re] at h0 h2 h3
  simp only [test, Fin.sum_univ_succ, uprobe]
  norm_num [slackJet,B,Bd,source,phase,comp,physJet,baseA,baseD,pow_two,
    Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,
    Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.neg_re,Complex.neg_im,
    Complex.div_re,Complex.div_im]
  simp [h0,h2,h3]; ring

set_option maxHeartbeats 2000000 in
private theorem v_affine (a d : F → ℂ) (k r : ℝ)
    (h0 : (physJet a d 0 0).re=0) (h1 : (physJet a d 1 1).re=0)
    (h2 : (physJet a d 2 2).re=0) :
    (test (slackJet a d k) (vprobe r)).re =
      4*k+2*r*((a 1).im - (d 0).im) := by
  norm_num [physJet,baseA,baseD,Complex.add_re,Complex.mul_re,Complex.mul_im,
    Complex.conj_re,Complex.conj_im,Complex.sub_re] at h0 h1 h2
  simp only [test, Fin.sum_univ_succ, vprobe]
  norm_num [slackJet,B,Bd,source,phase,comp,physJet,baseA,baseD,pow_two,
    Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,
    Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.neg_re,Complex.neg_im,
    Complex.div_re,Complex.div_im]
  simp [h0,h1,h2]; ring

/-- On actual balanced spinors the two opposite real Gram jets must cancel.
Only positivity on the two physical null-plane probe families is assumed. -/
theorem balanced_opposite_jet_cancellation (a d : F → ℂ) (k : ℝ)
    (hdiag : ∀ i, (physJet a d i i).re=0)
    (hu : ∀ r, 0 ≤ (test (slackJet a d k) (uprobe r)).re)
    (hv : ∀ r, 0 ≤ (test (slackJet a d k) (vprobe r)).re) :
    (physJet a d 0 2).re + (physJet a d 1 3).re = 0 := by
  have hx := affine_nonneg_all (4*k) (2*((a 2).re + (d 3).re)) (fun r => by
    have h := hu r
    rw [u_affine a d k r (hdiag 0) (hdiag 2) (hdiag 3)] at h
    linarith)
  have hy := affine_nonneg_all (4*k) (2*((a 1).im - (d 0).im)) (fun r => by
    have h := hv r
    rw [v_affine a d k r (hdiag 0) (hdiag 1) (hdiag 2)] at h
    linarith)
  norm_num [physJet,baseA,baseD,Complex.add_re,Complex.mul_re,Complex.mul_im,
    Complex.conj_re,Complex.conj_im,Complex.sub_re]
  linarith

#print axioms balanced_opposite_jet_cancellation

/-- Once the first opposite real jets cancel, controlled second-order sums
give a quartic bound on the deficit, without requiring either sign alone. -/
theorem quartic_deficit_of_cancelled_opposites (s t R u v : ℝ) (a d : F → ℂ)
    (hdiag : ∀ i, comp a d i i=1)
    (hp : Positive (calibrated ((1-s)/2) t (comp a d)))
    (hcancel : u+v=0)
    (h₀ : (comp a d 0 2).re ≤ s*u+R*s^2)
    (h₁ : (comp a d 1 3).re ≤ s*v+R*s^2) :
    1/2-t ≤ R*s^4 := by
  have h := opposite_pair_deficit_bound s t a d hdiag hp
  have hs : s*u+s*v=0 := by linear_combination s*hcancel
  have hb : min (comp a d 0 2).re (comp a d 1 3).re ≤ R*s^2 := by
    have hL := min_le_left (comp a d 0 2).re (comp a d 1 3).re
    have hR := min_le_right (comp a d 0 2).re (comp a d 1 3).re
    linarith only [hL,hR,h₀,h₁,hs]
  calc
    1/2-t ≤ s^2 * min (comp a d 0 2).re (comp a d 1 3).re := h
    _ ≤ s^2 * (R*s^2) := mul_le_mul_of_nonneg_left hb (sq_nonneg _)
    _ = R*s^4 := by ring
#print axioms quartic_deficit_of_cancelled_opposites

private theorem source_first (s : ℝ) (i j : F) :
    source ((1-s)/2) i j = B i j + (s:ℂ)*Bd i j := by
  unfold source B Bd
  norm_num [source, Complex.ofReal_div, Complex.ofReal_sub]
  ring

private theorem comp_second (a d : F → ℂ) (s : ℝ) (i j : F) :
    comp (fun k => baseA k+(s:ℂ)*a k) (fun k => baseD k+(s:ℂ)*d k) i j =
      comp baseA baseD i j + (s:ℂ)*physJet a d i j+(s:ℂ)^2*comp a d i j := by
  simp [comp,physJet,map_add,map_mul,Complex.conj_ofReal]
  ring

/-- The probe jet is the actual linear coefficient of the literal calibrated
matrix along the balanced spinor variation. All higher coefficients factor
by the square of the imbalance. -/
theorem calibrated_physical_jet_exact (a d : F → ℂ) (s k : ℝ) (i j : F) :
    calibrated ((1-s)/2) (1/2+s*k)
      (comp (fun l => baseA l+(s:ℂ)*a l) (fun l => baseD l+(s:ℂ)*d l)) i j =
    calibrated (1/2) (1/2) (comp baseA baseD) i j +
      (s:ℂ)*slackJet a d k i j +
      2*(s:ℂ)^2*(
        B i j^2*comp a d i j+2*B i j*Bd i j*physJet a d i j+
        Bd i j^2*comp baseA baseD i j+
        (s:ℂ)*(2*B i j*Bd i j*comp a d i j+Bd i j^2*physJet a d i j)+
        (s:ℂ)^2*Bd i j^2*comp a d i j) := by
  unfold calibrated
  rw [source_first, comp_second]
  unfold slackJet B
  norm_num [Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_div]
  ring

private def bsign : F → ℂ := ![1,-1,-1,1]

/-- The two probe families lie in the actual rank-one balanced slack kernel. -/
theorem balanced_calibrated_probes_are_null (r : ℝ) :
    test (calibrated (1/2) (1/2) (comp baseA baseD)) (uprobe r)=0 ∧
    test (calibrated (1/2) (1/2) (comp baseA baseD)) (vprobe r)=0 := by
  have hbase : calibrated (1/2) (1/2) (comp baseA baseD) =
      fun i j => bsign i * bsign j /2 := by
    funext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      norm_num [calibrated,source,phase,comp,baseA,baseD,bsign,pow_two,
        Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,
        Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.neg_re,Complex.neg_im,
        Complex.div_re,Complex.div_im]
  rw [hbase]
  constructor <;> simp [test,Fin.sum_univ_succ,uprobe,vprobe,bsign, map_add,map_sub,
    Complex.conj_ofReal] <;> ring

#print axioms calibrated_physical_jet_exact
#print axioms balanced_calibrated_probes_are_null
end D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeCalibratedProbe
