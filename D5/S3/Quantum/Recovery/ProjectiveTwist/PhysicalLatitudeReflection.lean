/- GID: D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeReflection
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeReflection
   mirror-E: none(waiver:fixed-original-four-source-chart)
   anchors: []
   utility: none
   digest: The antipodal recovery obstruction and exact reflection of actual physical latitude. -/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators ComplexConjugate

namespace D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeReflection

abbrev F := Fin 4
abbrev Mat := F → F → ℂ
local notation "cc" => starRingEnd ℂ

noncomputable section
def phase : F → ℂ := ![1,Complex.I,-1,-Complex.I]
def source (b : ℝ) (i j : F) : ℂ := ((1-b:ℝ):ℂ)+(b:ℂ)*phase i*cc (phase j)
def comp (a d : F → ℂ) (i j : F) : ℂ := cc (a i)*(a j)+cc (d i)*(d j)
def calibrated (b t : ℝ) (C : Mat) (i j : F) : ℂ :=
  2*source b i j^2*C i j - (if i=j then 1 else 0) - ((1-t:ℝ):ℂ)
def test (A : Mat) (z : F → ℂ) : ℂ :=
  ∑ i:F, ∑ j:F, cc (z i)*A i j*z j
def Positive (A : Mat) : Prop := ∀ z, 0 ≤ (test A z).re

def physical (b t : ℝ) : Prop :=
  ∃ a d : F → ℂ, (∀ i,comp a d i i=1) ∧ Positive (calibrated b t (comp a d))

private theorem phase_unit (i : F) : phase i*cc (phase i)=1 := by
  fin_cases i <;> norm_num [phase,Complex.I_sq]

private theorem antipodal_source (b : ℝ) :
    source b 0 2 = ((1-2*b:ℝ):ℂ) ∧ source b 2 0 = ((1-2*b:ℝ):ℂ) := by
  constructor <;> norm_num [source,phase,Complex.ofReal_sub] <;> ring

theorem antipodal_bound (b t : ℝ) (a d : F → ℂ)
    (hu : ∀ i,comp a d i i=1)
    (hpsd : Positive (calibrated b t (comp a d))) :
    1/2-(1-2*b)^2 ≤ t := by
  let A := calibrated b t (comp a d)
  have hdiag (i : F) : A i i=(t:ℂ) := by
    simp only [A,calibrated,source, hu i, ite_true]
    rw [mul_assoc (b:ℂ),phase_unit]
    push_cast
    ring
  have hco : (comp a d 0 2).re ≤ 1 := by
    have h0 := congrArg Complex.re (hu 0)
    have h2 := congrArg Complex.re (hu 2)
    simp only [comp,Complex.mul_re,Complex.conj_re,Complex.conj_im,
      Complex.add_re,Complex.one_re] at h0 h2 ⊢
    nlinarith only [h0,h2,sq_nonneg ((a 0).re-(a 2).re),sq_nonneg ((a 0).im-(a 2).im),
      sq_nonneg ((d 0).re-(d 2).re),sq_nonneg ((d 0).im-(d 2).im)]
  have hh := hpsd (![1,0,1,0] : F → ℂ)
  change 0≤(test A (![1,0,1,0] : F → ℂ)).re at hh
  have htest : test A (![1,0,1,0] : F → ℂ) = A 0 0+A 2 2+A 0 2+A 2 0 := by
    norm_num [test,Fin.sum_univ_four] ; ring
  rw [htest,hdiag 0,hdiag 2] at hh
  have h02 : A 0 2 = 2*((1-2*b:ℝ):ℂ)^2*(comp a d 0 2)-((1-t:ℝ):ℂ) := by
    simp only [A,calibrated,(antipodal_source b).1,show (0:F)≠2 by decide,
      ite_false,sub_zero]
  have h20 : A 2 0 = 2*((1-2*b:ℝ):ℂ)^2*(comp a d 2 0)-((1-t:ℝ):ℂ) := by
    simp only [A,calibrated,(antipodal_source b).2,show (2:F)≠0 by decide,
      ite_false,sub_zero]
  rw [h02,h20] at hh
  have hc : (comp a d 2 0).re = (comp a d 0 2).re := by
    simp only [comp,Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.add_re]
    ring
  norm_num [Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,pow_two] at hh
  rw [hc] at hh
  have hmul := mul_nonneg (sq_nonneg (1-2*b)) (sub_nonneg.mpr hco)
  nlinarith only [hh,hmul]

theorem middle_excludes_quarter (b t : ℝ) (hl : 1/4<b) (hu : b<3/4)
    (hp : physical b t) : 1/4 < t := by
  obtain ⟨a,d,hunit,hpsd⟩ := hp
  have h := antipodal_bound b t a d hunit hpsd
  have hh : 0 < (2*b-1/2)*(3/2-2*b) := mul_pos (by linarith) (by linarith)
  nlinarith only [hh,h]

def reflectRow (a : F → ℂ) (i : F) : ℂ := phase i^2*cc (a i)

private theorem reflected_source (b : ℝ) (i j : F) :
    source (1-b) i j * cc (phase i)*phase j = cc (source b i j) := by
  simp only [source,map_add,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
  have hi := phase_unit i
  have hj := phase_unit j
  push_cast
  calc
    _ = (b:ℂ)*cc (phase i)*phase j +
        (1-(b:ℂ))*(phase i*cc (phase i))*(phase j*cc (phase j)) := by ring
    _ = _ := by rw [hi,hj]; ring

theorem reflected_comp (a d : F → ℂ) (i j : F) :
    comp (reflectRow a) (reflectRow d) i j =
      (cc (phase i)*phase j)^2*cc (comp a d i j) := by
  simp only [comp,reflectRow,map_add,map_mul,map_pow,starRingEnd_self_apply]
  ring

theorem reflected_calibrated (b t : ℝ) (a d : F → ℂ) (i j : F) :
    calibrated (1-b) t (comp (reflectRow a) (reflectRow d)) i j =
      cc (calibrated b t (comp a d) i j) := by
  simp only [calibrated,reflected_comp,map_sub,map_mul,map_pow,Complex.conj_ofReal]
  have h : source (1-b) i j^2*(cc (phase i)*phase j)^2 =
      cc (source b i j)^2 := by
    rw [←mul_pow,←mul_assoc,reflected_source]
  have hite : cc (if i=j then (1:ℂ) else 0) = (if i=j then 1 else 0) := by
    split <;> simp
  rw [hite]
  simp only [map_ofNat]
  calc
    _ = 2 * (source (1-b) i j^2*(cc (phase i)*phase j)^2) * cc (comp a d i j) -
      (if i=j then 1 else 0) - ((1-t:ℝ):ℂ) := by ring
    _ = _ := by rw [h]

theorem positive_conjugate (A : Mat) (h : Positive A) :
    Positive (fun i j => cc (A i j)) := by
  intro z
  have hh := h (fun i => cc (z i))
  have he : test (fun i j => cc (A i j)) z = cc (test A (fun i => cc (z i))) := by
    simp only [test,map_sum,map_mul,starRingEnd_self_apply]
  rw [he,Complex.conj_re]
  exact hh

theorem physical_reflection (b t : ℝ) : physical b t ↔ physical (1-b) t := by
  have step (s : ℝ) : physical s t → physical (1-s) t := by
    rintro ⟨a,d,hu,hp⟩
    refine ⟨reflectRow a,reflectRow d,?_,?_⟩
    · intro i
      rw [reflected_comp,hu,map_one,mul_one,mul_comm (cc (phase i)),phase_unit,one_pow]
    · have he : calibrated (1-s) t (comp (reflectRow a) (reflectRow d)) =
          fun i j => cc (calibrated s t (comp a d) i j) := by
          funext i j
          exact reflected_calibrated s t a d i j
      rw [he]
      exact positive_conjugate _ hp
  refine ⟨step b,?_⟩
  intro h
  simpa using step (1-b) h

/-- Compose any proven lower shoulder with the native central obstruction.
The hypothesis uses the same physical matrix, not an abstract LP predicate. -/
theorem connect_symmetric_shoulders (l : ℝ)
    (hshoulder : ∀ b t : ℝ, l≤b → b≤1/4 → physical b t → 1/4<t)
    (b t : ℝ) (hl : l≤b) (hu : b≤1-l) (hp : physical b t) : 1/4<t := by
  by_cases h₁ : b≤1/4
  · exact hshoulder b t hl h₁ hp
  by_cases h₂ : b<3/4
  · exact middle_excludes_quarter b t (lt_of_not_ge h₁) h₂ hp
  · exact hshoulder (1-b) t (by linarith) (by linarith) ((physical_reflection b t).mp hp)

theorem balanced_attains_half : physical (1/2) (1/2) := by
  let a : F → ℂ := fun i => (1/2:ℂ)*cc (phase i)
  let d : F → ℂ := fun i => (((Real.sqrt 3/2:ℝ):ℂ))*phase i
  let u : F → ℂ := ![1,0,-1,0]
  let v : F → ℂ := ![0,1,0,-1]
  have hs : (((Real.sqrt 3/2:ℝ):ℂ))^2 = 3/4 := by
    have hr : (Real.sqrt 3 / 2)^2 = (3/4:ℝ) := by
      rw [div_pow,Real.sq_sqrt (by norm_num)]
      norm_num
    rw [← Complex.ofReal_pow,hr]
    norm_num
  have hcomp (i j : F) : comp a d i j =
      (1/4:ℂ)*phase i*cc (phase j) + (3/4:ℂ)*cc (phase i)*phase j := by
    unfold comp a d
    simp only [map_mul, map_div₀, map_one, map_ofNat, starRingEnd_self_apply, Complex.conj_ofReal]
    calc
      _ = (1/4:ℂ)*phase i*cc (phase j) + (((Real.sqrt 3/2:ℝ):ℂ))^2*cc (phase i)*phase j := by ring
      _ = _ := by rw [hs]
  refine ⟨a,d,?_,?_⟩
  · intro i
    have hrev : cc (phase i)*phase i=1 := by rw [mul_comm,phase_unit]
    rw [hcomp,mul_assoc (1/4:ℂ),mul_assoc (3/4:ℂ),phase_unit,hrev]
    norm_num
  · have hmatrix (i j : F) : calibrated (1/2) (1/2) (comp a d) i j =
        (1/2:ℂ)*(cc (u i)*u j+cc (v i)*v j) := by
      unfold calibrated
      rw [hcomp]
      fin_cases i <;> fin_cases j <;> norm_num [source,phase,u,v,Complex.ofReal_sub] <;>
        ring_nf <;> norm_num [Complex.I_sq]
    intro z
    have hprod (w : F → ℂ) :
        (∑ i:F, ∑ j:F, cc (z i)*(cc (w i)*w j)*z j) =
          cc (∑ i:F, w i*z i)*(∑ j:F, w j*z j) := by
      simp only [map_sum,map_mul,Finset.sum_mul_sum]
      congr 1
      funext i
      congr 1
      funext j
      ring
    have ht : test (calibrated (1/2) (1/2) (comp a d)) z =
        (1/2:ℂ)*(cc (∑ i:F,u i*z i)*(∑ j:F,u j*z j)+
                  cc (∑ i:F,v i*z i)*(∑ j:F,v j*z j)) := by
      simp only [test,hmatrix]
      conv_lhs =>
        enter [2,i,2,j]
        rw [show ∀ x y p q : ℂ, x*(1/2*(p+q))*y =
          (1/2)*(x*p*y+x*q*y) by intros; ring]
      simp only [←Finset.mul_sum,Finset.sum_add_distrib,hprod]
    rw [ht]
    simp only [Complex.mul_re,Complex.add_re,Complex.conj_re,Complex.conj_im]
    norm_num
    nlinarith only [sq_nonneg (∑ i:F,u i*z i).re,sq_nonneg (∑ i:F,u i*z i).im,
      sq_nonneg (∑ i:F,v i*z i).re,sq_nonneg (∑ i:F,v i*z i).im]

theorem balanced_exact (t : ℝ) : physical (1/2) t ↔ 1/2 ≤ t := by
  constructor
  · rintro ⟨a,d,hu,hp⟩
    simpa using antipodal_bound (1/2) t a d hu hp
  · intro ht
    obtain ⟨a,d,hu,hhalf⟩ := balanced_attains_half
    refine ⟨a,d,hu,?_⟩
    intro z
    have hh := hhalf z
    have hp : 0 ≤ (test (fun _ _ => ((t-1/2:ℝ):ℂ)) z).re := by
      have he : test (fun _ _ => ((t-1/2:ℝ):ℂ)) z =
          ((t-1/2:ℝ):ℂ)*cc (∑ i:F,z i)*(∑ i:F,z i) := by
        simp only [test,Fin.sum_univ_four,map_add]
        ring
      rw [he]
      simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
        Complex.conj_re,Complex.conj_im,zero_mul,sub_zero,add_zero]
      nlinarith only [mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg (∑ i:F,z i).re),
        mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg (∑ i:F,z i).im)]
    have he : test (calibrated (1/2) t (comp a d)) z =
        test (calibrated (1/2) (1/2) (comp a d)) z +
          test (fun _ _ => ((t-1/2:ℝ):ℂ)) z := by
      unfold test
      simp only [←Finset.sum_add_distrib]
      congr 1
      funext i
      congr 1
      funext j
      unfold calibrated
      push_cast
      ring
    rw [he,Complex.add_re]
    exact add_nonneg hh hp

end
end D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeReflection

#print axioms D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeReflection.antipodal_bound
#print axioms D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeReflection.middle_excludes_quarter
#print axioms D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeReflection.physical_reflection
#print axioms D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeReflection.connect_symmetric_shoulders
#print axioms D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeReflection.balanced_exact
