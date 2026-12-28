/- GID: D5/S3/Quantum/FourierCircuit/KramersCapMarkedGram
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/KramersCapMarkedGram
   mirror-E: none(waiver:physical-cap-marked-row-pair)
   anchors: []
   utility: none
   digest: Exact cap Gram thresholds and marked-pair sign forcing. -/
import D5.S3.Quantum.FourierCircuit.KramersNearMaximalMean
set_option autoImplicit false
namespace D5.S3.Quantum.FourierCircuit.KramersCapMarkedGram
theorem cap_marked_thresholds (m u v k : ℝ)
    (_hm : 0<m) (hm1 : m≤1) (hu : 0<u) (hv : 0<v)
    (hk : (63:ℝ)/65≤k) (hs : u+v=m)
    (hD : m^2+u^2+v^2=3*k^2/2)
    (hdet : 3*k^2/2-1≤2*m*u*v) :
    (479:ℝ)/500<m ∧ (717:ℝ)/2500<u ∧ (717:ℝ)/2500<v := by
  have hk2 : ((63:ℝ)/65)^2≤k^2 := by
    nlinarith only [hk,mul_nonneg (show 0≤k-63/65 by linarith) (show 0≤k+63/65 by linarith)]
  have huv : u*v=m^2-3*k^2/4 := by nlinarith only [hD,congrArg (fun x:ℝ=>x^2) hs]
  have huv0 : 0≤u*v := mul_nonneg hu.le hv.le
  have hmul : 3*k^2/2-1≤2*m*(u*v) := by simpa [mul_assoc] using hdet
  have hbound : 3*k^2/2-1≤2*(u*v) := by
    have hx : m*(u*v)≤1*(u*v) := mul_le_mul_of_nonneg_right hm1 huv0
    linarith
  constructor
  · by_contra! hbad
    have hm2 : m^2≤((479:ℝ)/500)^2 := by
      nlinarith only [mul_nonneg (show 0≤479/500-m by linarith) (show 0≤479/500+m by linarith)]
    have hprod : u*v≤((479:ℝ)/500)^2-3*((63:ℝ)/65)^2/4 := by linarith
    have h1 : m*(u*v)≤(479/500)*(u*v) := mul_le_mul_of_nonneg_right hbad huv0
    have h2 : (479/500:ℝ)*(u*v)≤(479/500)*(((479:ℝ)/500)^2-3*((63:ℝ)/65)^2/4) :=
      mul_le_mul_of_nonneg_left hprod (by norm_num)
    linarith
  · have hb (x y : ℝ) (hx : 0<x) (hy : 0<y) (hxy : x+y=m) (hxyprod : x*y=u*v) :
        (717:ℝ)/2500<x := by
      by_contra! hbad
      have hy1 : y≤1-x := by linarith
      have h1 : x*y≤x*(1-x) := mul_le_mul_of_nonneg_left hy1 hx.le
      have h2 : x*(1-x)≤(717/2500:ℝ)*(1-717/2500) := by
        nlinarith only [mul_nonneg (show 0≤717/2500-x by linarith) (show 0≤1-717/2500-x by linarith)]
      linarith
    exact ⟨hb u v hu hv hs rfl,hb v u hv hu (by linarith) (by ring)⟩
theorem cap_distinct_mark_forces_negative (a b c : ℝ)
    (ha : (479:ℝ)/500<a) (hb : b< -(717:ℝ)/2500)
    (hdet : a^2+b^2+c^2-2*a*b*c≤1) :
    c<0 := by
  by_contra! hc
  have hA : ((479:ℝ)/500)^2<a^2 := by
    nlinarith only [mul_pos (show 0<a-479/500 by linarith) (show 0<a+479/500 by linarith)]
  have hB : ((717:ℝ)/2500)^2<b^2 := by
    nlinarith only [mul_pos (show 0< -b-717/2500 by linarith) (show 0< -b+717/2500 by linarith)]
  have hab : a*b≤0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have habc : a*b*c≤0 := mul_nonpos_of_nonpos_of_nonneg hab hc
  nlinarith only [hdet,hA,hB,habc,sq_nonneg c]
theorem cap_same_mark_forces_positive (a b c : ℝ)
    (ha : (479:ℝ)/500<a) (hb : (479:ℝ)/500<b)
    (hdet : a^2+b^2+c^2-2*a*b*c≤1) :
    0<c := by
  by_contra! hc
  have hA : ((479:ℝ)/500)^2<a^2 := by
    nlinarith only [mul_pos (show 0<a-479/500 by linarith) (show 0<a+479/500 by linarith)]
  have hB : ((479:ℝ)/500)^2<b^2 := by
    nlinarith only [mul_pos (show 0<b-479/500 by linarith) (show 0<b+479/500 by linarith)]
  have hab : 0≤a*b := mul_nonneg (by linarith) (by linarith)
  have habc : a*b*c≤0 := mul_nonpos_of_nonneg_of_nonpos hab hc
  nlinarith only [hdet,hA,hB,habc,sq_nonneg c]

open scoped Quaternion
abbrev H := ℍ[ℝ]
theorem real_trace_mul_comm (A B : H) : (A*B).re=(B*A).re := by simp; ring

/-- Exact real Gram constraint for two unit quaternions and 1. -/
theorem quaternion_pair_gram (A B : H)
    (ha : Quaternion.normSq A=1) (hb : Quaternion.normSq B=1) :
    A.re^2+B.re^2+(A*star B).re^2-2*A.re*B.re*(A*star B).re≤1 := by
  have hA : A.imI^2+A.imJ^2+A.imK^2=1-A.re^2 := by
    simp [Quaternion.normSq] at ha
    nlinarith
  have hB : B.imI^2+B.imJ^2+B.imK^2=1-B.re^2 := by
    simp [Quaternion.normSq] at hb
    nlinarith
  have hC : (A*star B).re=A.re*B.re+A.imI*B.imI+A.imJ*B.imJ+A.imK*B.imK := by simp
  have hsq :
      (A.imI^2+A.imJ^2+A.imK^2)*(B.imI^2+B.imJ^2+B.imK^2)-
      (A.imI*B.imI+A.imJ*B.imJ+A.imK*B.imK)^2 =
      (A.imI*B.imJ-A.imJ*B.imI)^2+
      (A.imI*B.imK-A.imK*B.imI)^2+(A.imJ*B.imK-A.imK*B.imJ)^2 := by ring
  rw [hA,hB] at hsq
  rw [hC]
  nlinarith only [hsq,sq_nonneg (A.imI*B.imJ-A.imJ*B.imI),sq_nonneg (A.imI*B.imK-A.imK*B.imI),sq_nonneg (A.imJ*B.imK-A.imK*B.imJ)]

/-- Actual relative quaternion row rebase yields the physical pair-dot
Gram determinant constraint, not merely an abstract correlation model. -/
theorem actual_relative_pair_gram (u0 u1 v0 v1 : H)
    (hu0 : Quaternion.normSq u0=1) (hu1 : Quaternion.normSq u1=1)
    (hv0 : Quaternion.normSq v0=1) (hv1 : Quaternion.normSq v1=1) :
    let a:=(u0*star u1).re
    let b:=(v0*star v1).re
    let c:=((star u0*v0)*star (star u1*v1)).re
    a^2+b^2+c^2-2*a*b*c≤1 := by
  let A:=u0*star u1
  let B:=v0*star v1
  have hA : Quaternion.normSq A=1 := by dsimp [A]; rw [map_mul,Quaternion.normSq_star,hu0,hu1,mul_one]
  have hB : Quaternion.normSq B=1 := by dsimp [B]; rw [map_mul,Quaternion.normSq_star,hv0,hv1,mul_one]
  have hc : ((star u0*v0)*star (star u1*v1)).re=(A*star B).re := by
    simp only [star_mul,star_star]
    calc
      _=(star u0*(v0*star v1*u1)).re := by simp only [mul_assoc]
      _=((v0*star v1*u1)*star u0).re := real_trace_mul_comm _ _
      _=(B*star A).re := by simp [A,B,mul_assoc,star_mul]
      _=(A*star B).re := by
        rw [←Quaternion.re_star (B*star A),star_mul,star_star]
  change A.re^2+B.re^2+((star u0*v0)*star (star u1*v1)).re^2-
    2*A.re*B.re*((star u0*v0)*star (star u1*v1)).re≤1
  rw [hc]
  exact quaternion_pair_gram A B hA hB

end D5.S3.Quantum.FourierCircuit.KramersCapMarkedGram
#print axioms D5.S3.Quantum.FourierCircuit.KramersCapMarkedGram.cap_marked_thresholds
#print axioms D5.S3.Quantum.FourierCircuit.KramersCapMarkedGram.cap_distinct_mark_forces_negative

#print axioms D5.S3.Quantum.FourierCircuit.KramersCapMarkedGram.actual_relative_pair_gram
