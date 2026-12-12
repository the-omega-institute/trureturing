/- GID: D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeExactHalf
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeExactHalf
   mirror-E: none(waiver:fixed-original-four-source-chart)
   anchors: []
   utility: none
   digest: A two-spinor companion makes one half exactly feasible with rank-one calibrated slack in the original latitude chart. -/
import D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeRankTwoCubic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
open scoped ComplexConjugate BigOperators
namespace D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeExactHalf
open D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeRankTwoCubic
local notation "cc" => starRingEnd ℂ
local notation "I" => Complex.I
noncomputable section
private def A (a r : ℝ) (u k : ℂ) : F → ℂ := ![cc u, 0, -I*u*a, u*r*k]
private def D (a r : ℝ) (u k : ℂ) : F → ℂ := ![0,-I*cc u*k,-I*u*r,-u*a*k]
private def C (a r : ℝ) (u k : ℂ) : F → F → ℂ :=
 ![![1,0,-I*a*u^2,r*k*u^2],
   ![0,1,r*(cc k)*u^2,-I*a*u^2],
   ![I*a*(cc u)^2,r*k*(cc u)^2,1,0],
   ![r*(cc k)*(cc u)^2,I*a*(cc u)^2,0,1]]
private theorem comp_eq (a r : ℝ) (u k : ℂ)
    (hu : cc u*u=1) (hk : cc k*k=1) (ha : (a:ℂ)^2+(r:ℂ)^2=1) (i j : F) :
    comp (A a r u k) (D a r u k) i j=C a r u k i j := by
  have hii : I*I = -1 := Complex.I_mul_I
  fin_cases i <;> fin_cases j <;>
    simp [comp,A,D,C,map_mul,Complex.conj_I] <;>
    grind

private def src (s : ℝ) (G : ℂ) : F → F → ℂ :=
 ![![1,cc G,s,G], ![G,1,cc G,s], ![s,G,1,cc G], ![cc G,s,G,1]]
private def out (u : ℂ) : F → ℂ := ![u^2,-u^2,-(cc u)^2,(cc u)^2]
set_option maxHeartbeats 2000000 in
private theorem cal_eq (s a r : ℝ) (G u k : ℂ)
    (hu : cc u*u=1)
    (hlo : u^2-(cc u)^2=4*I*(s:ℂ)^2*a)
    (hhi : u^2+(cc u)^2=2*(1+(s:ℂ)^2)*r)
    (hh : 2*G^2*k=1+(s:ℂ)^2)
    (hH : 2*(cc G)^2*(cc k)=1+(s:ℂ)^2)
    (i j : F) :
    2*(src s G i j)^2*(C a r u k i j) - (if i=j then 1 else 0) - 1/2
      = out u i * cc (out u j)/2 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [src,C,out,map_mul,map_pow] <;>
    grind

private theorem two_sq_eq (s a r : ℝ) (ha : a^2+r^2=1)
    (h : a^2*(1+2*s^2-3*s^4)=s^2*(2+s^2)) :
    ((1+s^2)*r)^2 + (2*s^2*a)^2=1 := by
  linear_combination (1+s^2)^2 * ha - h

private theorem reals (s : ℝ) (hs2 : s^2≤1/2) :
    ∃ a r : ℝ, 0≤a ∧ 0≤r ∧ a^2+r^2=1 ∧
      ((1+s^2)*r)^2 + (2*s^2*a)^2=1 := by
  let Dn := (1-s^2)*(1+3*s^2)
  have hD : 0<Dn := by
    dsimp [Dn]
    exact mul_pos (by linarith) (by positivity)
  let A2 := s^2*(2+s^2)/Dn
  have hA : 0≤A2 := by positivity
  have hh : s^2*(2+s^2)≤Dn := by
    dsimp [Dn]
    have hz : 0 ≤ (1-2*s^2)*(1+2*s^2) := mul_nonneg (by linarith) (by positivity)
    nlinarith only [hz]
  have hA1 : A2≤1 := (div_le_one hD).2 hh
  let a := Real.sqrt A2
  let r := Real.sqrt (1-A2)
  have haa : a^2=A2 := Real.sq_sqrt hA
  have hrr : r^2=1-A2 := Real.sq_sqrt (sub_nonneg.mpr hA1)
  have hsums : a^2+r^2=1 := by rw [haa,hrr]; ring
  refine ⟨a,r,Real.sqrt_nonneg _,Real.sqrt_nonneg _,hsums,two_sq_eq s a r hsums ?_⟩
  rw [haa]
  unfold A2 Dn
  have hb : 1-s^2 ≠ 0 := by linarith
  have hc : 1+3*s^2 ≠ 0 := by positivity
  field_simp
  ring

private theorem halfPhase (c d : ℝ) (hc : 0≤c) (hd : 0≤d) (h : c^2+d^2=1) :
    ∃ u : ℂ, cc u*u=1 ∧ u^2-(cc u)^2=2*I*d ∧ u^2+(cc u)^2=2*c := by
  have hc1 : c≤1 := by nlinarith [sq_nonneg d,sq_nonneg (c-1)]
  let x := Real.sqrt ((1+c)/2)
  let y := Real.sqrt ((1-c)/2)
  have hx : x^2=(1+c)/2 := Real.sq_sqrt (by linarith)
  have hy : y^2=(1-c)/2 := Real.sq_sqrt (by linarith)
  have hxy0 : 0≤2*x*y := by positivity
  have hsq : (2*x*y)^2=d^2 := by
    rw [mul_pow,mul_pow,hx,hy]
    nlinarith only [h]
  have hxy : 2*x*y=d := by
    nlinarith only [hsq,hxy0,hd,sq_nonneg (2*x*y-d)]
  refine ⟨⟨x,y⟩, ?_, ?_, ?_⟩ <;>
    apply Complex.ext <;>
    simp [pow_two, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im] <;>
    nlinarith only [hx,hy,hxy]

private def G (s : ℝ) : ℂ := (((1+s)/2:ℝ):ℂ)+I*(((1-s)/2:ℝ):ℂ)
private theorem transport (s : ℝ) :
    ∃ k : ℂ, cc k*k=1 ∧ 2*(G s)^2*k=1+(s:ℂ)^2 ∧
      2*(cc (G s))^2*(cc k)=1+(s:ℂ)^2 := by
  let g := G s
  have h2 : cc (2:ℂ)=2 := by exact map_ofNat (cc) 2
  have hprod : 2*g*(cc g)=1+(s:ℂ)^2 := by
    simp [g,G,map_add,map_mul,Complex.conj_I,h2]
    have hii : I^2 = -1 := Complex.I_sq
    linear_combination -((1-(s:ℂ))/2)^2*2*hii
  have h1 : (1:ℂ)+(s:ℂ)^2 ≠ 0 := by
    exact_mod_cast (show (1:ℝ)+s^2≠0 by positivity)
  have hg : g≠0 := by
    intro h
    apply h1
    rw [←hprod,h,mul_zero,zero_mul]
  have hcg : cc g≠0 := (map_ne_zero (cc)).2 hg
  let k := cc g/g
  refine ⟨k, ?_, ?_, ?_⟩
  · simp [k]
    field_simp
  · change 2*g^2*(cc g/g)=_
    field_simp
    linear_combination hprod
  · have hz : 2*g^2*k=1+(s:ℂ)^2 := by
      unfold k
      field_simp
      linear_combination hprod
    have h := congrArg (cc) hz
    simpa [g,h2,map_mul,map_pow,map_add] using h

private theorem source_eq (s : ℝ) (i j : F) : source ((1-s)/2) i j = src s (G s) i j := by
  have h2 : cc (2:ℂ)=2 := by exact map_ofNat (cc) 2
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [source,phase,src,G,h2,Complex.add_re,Complex.add_im,Complex.mul_re,
      Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.I_re,Complex.I_im] <;> ring

private theorem outer_positive (v : F → ℂ) : Positive (fun i j => v i * cc (v j)/2) := by
  intro z
  let p := ∑ i:F, cc (z i)*v i
  have h : test (fun i j => v i * cc (v j)/2) z=p*(cc p)/2 := by
    unfold test p
    simp only [map_sum,map_mul,Complex.conj_conj,div_eq_mul_inv]
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [h]
  norm_num [Complex.div_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith only [sq_nonneg p.re,sq_nonneg p.im]

/-- The original rank-two companion has unit sites and rank-one calibrated slack at one half. -/
theorem rank_one_half_certificate (s : ℝ) (hs2 : s^2≤1/2) :
    ∃ A D z : F → ℂ, (∀ i, comp A D i i=1) ∧ (∀ i, cc (z i)*z i=1) ∧
      calibrated ((1-s)/2) (1/2) (comp A D) =
        (fun i j => z i*cc (z j)/2) := by
  obtain ⟨a,r,ha,hr,hu,h⟩ := reals s hs2
  obtain ⟨u,hu1,hu2,hu3⟩ := halfPhase ((1+s^2)*r) (2*s^2*a)
    (by positivity) (by positivity) h
  have hi : u^2-(cc u)^2=4*I*(s:ℂ)^2*a := by
    rw [hu2]; push_cast; ring
  have hj : u^2+(cc u)^2=2*(1+(s:ℂ)^2)*r := by
    rw [hu3]; push_cast; ring
  have ha' : (a:ℂ)^2+(r:ℂ)^2=1 := by exact_mod_cast hu
  obtain ⟨k,hk,hK,hk'⟩ := transport s
  refine ⟨A a r u k, D a r u k, out u, ?_, ?_, ?_⟩
  · intro i
    rw [comp_eq a r u k hu1 hk ha']
    fin_cases i <;> rfl
  · intro i
    fin_cases i <;> simp [out,map_pow] <;> grind
  · funext i j
    unfold calibrated
    rw [source_eq s i j, comp_eq a r u k hu1 hk ha']
    norm_num only [show (1-(1/2:ℝ))=1/2 by norm_num, Complex.ofReal_div,
      Complex.ofReal_ofNat,Complex.ofReal_one]
    exact cal_eq s a r (G s) u k hu1 hi hj hK hk' i j

/-- Exact half feasibility for the original four-source latitude. -/
theorem rank_two_exact_half (s : ℝ) (hs2 : s^2≤1/2) : physical ((1-s)/2) (1/2) := by
  obtain ⟨A,D,z,hdiag,_,hcal⟩ := rank_one_half_certificate s hs2
  exact ⟨A,D,hdiag,hcal.symm ▸ outer_positive z⟩

#print axioms rank_one_half_certificate
#print axioms rank_two_exact_half
end
end D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeExactHalf
